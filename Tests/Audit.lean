/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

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
* Limitation: private declarations of imported modules are not visible in the importing module,
  and the lookup by module sees only the constants the environment lists. They are covered through
  the precomputed lists of axioms (`exportedAxiomsExt`) of the public declarations that use them, since
  `Lean.collectAxioms` of an imported constant is a lookup of the list stored with its module.

The check is guarded against passing vacuously: it asserts a lower bound on the number of checked
constants and that known declarations were among them (basic ext lemmas, the exactness toolkit, and
the error bounds: the `Float` rounding instances, `floorToIntegral` exactness, the kernel,
`rnorm`, matrix, backward, `logSumExp` and interpolation bounds), and a negative test shows that the
per-constant check flags a postulate.
-/

namespace NumLean.Tests.Audit

open Lean Elab Command

/-- The axioms that the library may depend on. -/
meta def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of `c` outside `allowedAxioms`. -/
meta def offendingAxioms (c : Name) : CoreM (Array Name) := do
  let axs ← collectAxioms c
  return axs.filter (fun a => !allowedAxioms.contains a)

/-- Is the module `m` `NumLean` or one of its submodules? -/
meta def isLibraryModule (m : Name) : Bool := Name.isPrefixOf `NumLean m

/-- The safe constants defined in the library modules. -/
meta def libraryConstants (env : Environment) : Array Name :=
  let isLib := env.header.moduleNames.map isLibraryModule
  env.constants.fold (init := #[]) fun acc n info =>
    if info.isUnsafe then acc
    else match env.getModuleIdxFor? n with
      | some idx => if isLib[idx.toNat]! then acc.push n else acc
      | none => acc

/-- Run the audit: fail if a safe library constant depends on an extra postulate outside `allowedAxioms`. -/
elab "#audit_numlean_axioms" : command => liftTermElabM do
  let env ← getEnv
  let names := libraryConstants env
  let mut bad : Array (Name × Array Name) := #[]
  for n in names do
    let off ← offendingAxioms n
    unless off.isEmpty do bad := bad.push (n, off)
  unless bad.isEmpty do
    let lines := bad.toList.map fun (n, off) => m!"{n}: {off.toList}"
    throwError "{bad.size} library constants depend on axioms outside \
      `propext`, `Classical.choice`, `Quot.sound`:{indentD (MessageData.joinSep lines Format.line)}"
  -- Guards against a vacuous pass.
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

/-- A theorem proved by the native-code decision tactic, for the negative test only. This module
is not a library module, so `#audit_numlean_axioms` does not check it. -/
theorem nativeDecideWitness : 2 ^ 10 = 1024 := by native_decide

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
