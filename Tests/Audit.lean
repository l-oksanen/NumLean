/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# Axiom audit of the library

At build time, every safe constant that is defined in a module `NumLean` or `NumLean.*` must depend
only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The check runs
once, in the `#audit_numlean_axioms` command below, and is silent on success. It fails on
`sorryAx`, on the per-theorem axiom `<theorem>._native.native_decide.ax_*` of the native-code decision
tactic, on `lcProof` in safe code, and on any declared postulate.

What is covered and what is not:

* Covered: all constants whose defining module (`Environment.getModuleIdxFor?`) is `NumLean` or
  starts with `NumLean.`. `NumLeanAll` and `Tests.*` are excluded.
* Skipped: `unsafe` constants. They are the run-time bodies behind `implemented_by` and may
  legitimately use `lcProof`; the kernel already forbids safe constants from referring to them.
* Private declarations are covered as well. This file is no module, so it sees all declarations and all proofs of
  the modules that it imports.

The check is guarded against passing vacuously: it asserts a lower bound on the number of checked
constants and that known declarations were among them (basic ext lemmas, the exactness toolkit, and
the error bounds: the `Float` rounding instances, `floorToIntegral` exactness, the kernel,
`rnorm`, matrix, backward, `logSumExp` and interpolation bounds), and a negative test shows that the
per-constant check flags a postulate.
-/

namespace NumLean.Tests.Audit

open Lean Elab Command

/-- The axioms that the library may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of `c` outside `allowedAxioms`. -/
def offendingAxioms (c : Name) : CoreM (Array Name) := do
  let axs ← collectAxioms c
  return axs.filter (fun a => !allowedAxioms.contains a)

/-- The axioms that some of the constants `cs` depend on. One walk visits each constant once, and `collectAxioms`
walks through Mathlib again for each constant. -/
def axiomsOfAll (env : Environment) (cs : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := cs
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some info := env.find? c then
      if info matches .axiomInfo _ then axs := axs.push c
      todo := todo ++ info.getUsedConstantsAsSet.toArray
  return axs

/-- Is the module `m` `NumLean` or one of its submodules? -/
def isLibraryModule (m : Name) : Bool := Name.isPrefixOf `NumLean m

/-- The safe constants defined in the library modules. -/
def libraryConstants (env : Environment) : Array Name :=
  let isLib := env.header.moduleNames.map isLibraryModule
  env.constants.fold (init := #[]) fun acc n info =>
    if info.isUnsafe then acc
    else match env.getModuleIdxFor? n with
      | some idx => if isLib[idx.toNat]! then acc.push n else acc
      | none => acc

set_option trustEvalAsAxioms true in
/-- A theorem proved by the native-code decision tactic, for the negative test only. This module
is not a library module, so `#audit_numlean_axioms` does not check it. -/
theorem nativeDecideWitness : 2 ^ 10 = 1024 := by native_decide

/-- Run the audit: fail if a safe library constant depends on an extra postulate outside `allowedAxioms`. -/
elab "#audit_numlean_axioms" : command => liftTermElabM do
  let env ← getEnv
  let names := libraryConstants env
  let mut bad : Array (Name × Array Name) := #[]
  unless (axiomsOfAll env names).all allowedAxioms.contains do
    for n in names do
      let off ← offendingAxioms n
      unless off.isEmpty do bad := bad.push (n, off)
  unless bad.isEmpty do
    let lines := bad.toList.map fun (n, off) => m!"{n}: {off.toList}"
    throwError "{bad.size} library constants depend on axioms outside \
      `propext`, `Classical.choice`, `Quot.sound`:{indentD (MessageData.joinSep lines Format.line)}"
  -- Guards against a vacuous pass.
  unless allowedAxioms.all (axiomsOfAll env names).contains && (axiomsOfAll env #[``nativeDecideWitness]).any (!allowedAxioms.contains ·) do
    throwError "the walk does not find the axioms"
  if names.size < 5000 then
    throwError "audit checked only {names.size} constants, expected thousands"
  for n in [``NumLean.Buffer.Lemmas.ext, ``NumLean.ArrayType.ext, ``Float.Model.UnpackedFloat.toNat_one_append,
      ``NumLean.Rounding.SumTree.eval_error_le, ``NumLean.Rounding.gamma_add_le,
      ``Float.Model.UnpackedFloat.toReal_add_error_le,
      ``Float.Model.UnpackedFloat.toReal_ofScientific_error_le,
      -- Instances, kernel bounds, derived results.
      ``NumLean.LawfulRoundingROps.isRoundingModel, ``NumLean.instLawfulRoundingROpsFloat64,
      ``NumLean.instIEEEBinaryFloat64, ``NumLean.instIEEEBinaryFloat32,
      ``NumLean.instLawfulRoundingROpsFloat32, ``NumLean.IEEEBinary.add_error_le,
      ``NumLean.instLawfulRoundingTensorRingOpsBufferFloat64,
      ``NumLean.instLawfulRoundingComplexTensorRingOpsBufferComplex64Float64,
      ``Float.Model.UnpackedFloat.toReal_floorToIntegral,
      ``NumLean.ArrayType.lawfulRoundingTensorRingOps, ``NumLean.Tensor.Lemmas.rnorm_error_le,
      ``NumLean.Tensor.Lemmas.matVecMul_error_le, ``NumLean.Tensor.Lemmas.dot_backward,
      ``NumLean.Tensor.Lemmas.logSumExp_error_le_of_huge_spread,
      ``NumLean.Tensor.Lemmas.linearInterp_error_le] do
    unless names.contains n do
      throwError "audit did not check `{n}`"

/-- Negative test: the per-constant check flags `sorryAx` and the axiom of `native_decide`. -/
elab "#audit_negative_test" : command => liftTermElabM do
  let off ← offendingAxioms ``sorryAx
  unless off.contains ``sorryAx do
    throwError "audit did not flag the postulate `sorryAx`: {off.toList}"
  let off ← offendingAxioms ``nativeDecideWitness
  unless off.any fun a => (`native_decide).isSuffixOf a.getPrefix do
    throwError "audit did not flag the axiom of `native_decide`: {off.toList}"
  -- A constant that uses only the standard axioms is not flagged.
  let off ← offendingAxioms ``Nat.add_comm
  unless off.isEmpty do
    throwError "audit flagged `Nat.add_comm`: {off.toList}"

#audit_negative_test

#audit_numlean_axioms

end NumLean.Tests.Audit
