/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-!
# The host JIT: what a user cannot do

Elaboration-time checks (no group to run) of the attack list of the host JIT (`docs/design/host-jit.md`):

* **the certificate of a host scalar cannot be made**: `HostScalar.Seal R Rs p ops arr flat` has no constructor;
  the certificates of NumLean (`hostCert64`, `hostCert32`) are of one scalar, one storage, one precision and
  NumLean's instances each, so they certify no other (`Float64` at binary32, `Float32` as `Float64`);
* **a model whose operations are not NumLean's cannot carry it** (the probe of the review,
  `review-jit-platform.md`: an `ROps Float` whose `mul` adds, with the certificate `some hostScalar64`): refused at
  every reader of the certificate, the class `HasHostScalar`, `kernelOpsAt`, the launches `launchWith` and
  `launchNewWith`, the maps of the host scalars (`Jit.mapB`, `Jit.zipB`), `kernelServed`, `HostScalar.select`, and
  likewise for `ArrayType`, `HasDefaultFlatRepr` (an `ArrayType` is lawful, `get_eq`, so one that reads other values
  cannot be written; the index is the binding all the same); and at run time (the group
  `KernelLang.Host.JitAttacks.run`) such a model without the certificate computes the logical value through the
  launches of the host, the generic call sites of `@[jit_precompile]`, a concrete `Tensor.ofFnK` and `Tensor.map`;
* **the precompiled code is bound to the instances too**: `Host.Cert` is indexed by `ROps`, `@[kernel_extern]`
  refuses to certify a kernel where the instances at the scalar are not NumLean's, and the registry finds no code
  for them;
* **a prepared kernel holds the cell of its kernel** (`Prepared.cell_eq`), and the `extern`s that put a code
  address or a value of any type somewhere (`Cell.set`, `Jit.add`, `Jit.resolve`, `memoForImpl`,
  `memoName`) are `unsafe`, and so is the reader of a name (`Kernel.memoNameOf`), which depends on what ran before;
* **a safe declaration cannot register an address** for the text of a kernel (`registerText`), nor use what
  `kernel_precompile` generates;
* **a certificate from `Classical.choice`** (the type is `Nonempty`) is noncomputable: no compiled code can hold it,
  so no instance that runs can carry it;
* **`@[jit_precompile …]`** names only the host scalars, and on a declaration that exists already it is an error
  (it would have no effect);
* **the linter** `linter.numlean.jitSites` warns at a generic `Tensor.ofFnK` without the attribute, and is quiet
  with it;
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.JitAttacks

open NumLean NumLean.Tensor NumLean.KernelLang

/-! ### A term that elaboration refuses -/

open Lean Elab Command Term in
/-- `#refuse_term "s" t`: the elaboration of `t` (errors raised, not recovered) fails with a message that mentions
one of the `|`-separated words of `s` (any message when `s` is empty); an error when it succeeds. -/
elab "#refuse_term " s:str t:term : command => do
  let r ← liftTermElabM do
    try
      let e ← withoutErrToSorry <| Term.elabTermAndSynthesize t none
      let e ← instantiateMVars e
      Meta.check e
      if e.hasSyntheticSorry then return some "sorry" else return none
    catch ex => return some (← ex.toMessageData.toString)
  match r with
  | none => throwError "#refuse_term: the term was accepted"
  | some msg =>
    unless s.getString.isEmpty || (s.getString.splitOn "|").any (fun a => (msg.splitOn a).length > 1) do
      throwError "#refuse_term: refused, but the message does not mention `{s.getString}`:\n{msg}"
    logInfo m!"refused"

/-! ### The certificate -/

/-- info: refused -/
#guard_msgs in
#refuse_term "Seal" (hostCert64 : HostScalar.Seal Float64 (Buffer Float64) .f32 inferInstance inferInstance inferInstance)

/-- info: refused -/
#guard_msgs in
#refuse_term "HostScalar" (hostScalar64 : HostScalar Float32 (Buffer Float32))

/--
error: `Classical.choice` not supported by code generator; consider marking definition as `noncomputable`
-/
#guard_msgs in
def forged : HostScalar Float64 (Buffer Float64) := ⟨.f64, Classical.choice inferInstance⟩

/-! ### A model whose operations are not NumLean's cannot carry the certificate

The probe of the review (`review-jit-platform.md`, must-fix 1): `ROps Float` with `mul := (· + ·)`, NumLean's
`Buffer` storage, and the certificate of `Float64`. Before the certificate was indexed by the instances, the host's
`KernelOps` ran the C of `x * x` (`9.0` at `3.0`) where the logic says `x + x` (`6.0`). Every reader of the
certificate is refused. -/

/-- An `ROps Float` whose `mul` adds: not NumLean's. -/
@[instance_reducible] def weirdROps : ROps Float := { (inferInstance : ROps Float) with mul := fun a b => a + b }

section Weird
attribute [local instance 100000] weirdROps

/-- info: refused -/
#guard_msgs in
#refuse_term "HostScalar|instROpsFloat64|instArrayTypeBuffer" (hostScalar64 : HostScalar Float (Buffer Float))

-- The class that carries it to generic code.
/-- info: refused -/
#guard_msgs in
#refuse_term "HostScalar|instROpsFloat64|instArrayTypeBuffer" (⟨some hostScalar64⟩ : HasHostScalar Float (Buffer Float))

-- The instance of `Float64` is not found at these operations.
/-- info: refused -/
#guard_msgs in
#refuse_term "HasHostScalar" (inferInstance : HasHostScalar Float (Buffer Float))

-- The host's `KernelOps` at a given certificate.
/-- info: refused -/
#guard_msgs in
#refuse_term "HostScalar|instROpsFloat64|instArrayTypeBuffer" (KernelLang.Host.Jit.kernelOpsAt (Rs := Buffer Float) (some hostScalar64) : KernelOps Float)

-- The maps of the host scalars.
/-- info: refused -/
#guard_msgs in
#refuse_term "HostScalar|instROpsFloat64|instArrayTypeBuffer" (KernelLang.Host.Jit.mapB (K := Float) (Rt := fun s => SmallTensor Float s) hostScalar64)

-- The launches at a certificate.
/-- info: refused -/
#guard_msgs in
#refuse_term "HostScalar|instROpsFloat64|instArrayTypeBuffer" (KernelLang.Host.Jit.launchWith (R := Float) (Rs := Buffer Float)
  (Rt := fun s => SmallTensor Float s) (some hostScalar64))

/-- info: refused -/
#guard_msgs in
#refuse_term "HostScalar|instROpsFloat64|instArrayTypeBuffer" (KernelLang.Host.Jit.launchNewWith (R := Float) (Rs := Buffer Float)
  (Rt := fun s => SmallTensor Float s) (some hostScalar64))

-- Whether the JIT serves a kernel.
/-- info: refused -/
#guard_msgs in
#refuse_term "HostScalar|instROpsFloat64|instArrayTypeBuffer" (KernelLang.Host.Jit.kernelServed (R := Float) (Rs := Buffer Float) hostScalar64)

-- The choice of the generic call sites of `@[jit_precompile]`.
/-- info: refused -/
#guard_msgs in
#refuse_term "HostScalar|instROpsFloat64|instArrayTypeBuffer" (HostScalar.select (R := Float) (Rs := Buffer Float) (some hostScalar64)
  (fun _ => (0 : Nat)) (fun _ => 1) (fun _ => 2))

/-- The registry has no compiled code for these instances: the instance of the family of the library at `Float` is
the default one (no member), so a launch through the registry runs the semantics. -/
example : (inferInstance : KernelLang.Host.HasFamilyCode KernelLang.Host.maxVar64 Float) =
    KernelLang.Host.HasFamilyCode.none KernelLang.Host.maxVar64 Float := rfl

#guard ((inferInstance : KernelLang.Host.HasFamilyCode KernelLang.Host.maxVar64 Float).family 0).isNone

/-- A store kernel of the library, under another name. -/
def axpyAgain : KernelLang.StoreKernel := KernelLang.updN .mul 1

/--
error: kernel_extern: the instances `ROps NumLean.Float64`, `ArrayType (Buffer NumLean.Float64) NumLean.Float64`, `HasDefaultFlatRepr NumLean.Float64 (Buffer NumLean.Float64)` found here are not NumLean's: the compiled C computes IEEE arithmetic, and a launch is logically the kernel computed with these instances, so the C is not certified for them (`Host.Attr.hostInstancesOK`).
-/
#guard_msgs in
attribute [kernel_extern] axpyAgain

end Weird

-- With NumLean's instances the registry has the code of the family: its member `0` is compiled (so the example
-- above, where the instance is the default one with no member, is not vacuous).
#guard ((inferInstance : KernelLang.Host.HasFamilyCode KernelLang.Host.maxVar64 Float).family 0).isSome

/-! ### The cell of a prepared kernel, and the `unsafe` externs -/

/-- info: refused -/
#guard_msgs in
#refuse_term "" (fun (k1 k2 : KernelLang.Kernel) =>
  ({ KernelLang.Host.Jit.Prepared.ofKernel k2 "x" with cell := (KernelLang.Host.Jit.Prepared.ofKernel k1 "x").cell } :
    KernelLang.Host.Jit.Prepared k2))

/--
error: (kernel) invalid declaration, it uses unsafe declaration 'NumLean.KernelLang.Host.Jit.add'
-/
#guard_msgs in
def addBody : BaseIO Unit := KernelLang.Host.Jit.add "a key" "a text" 1

/--
error: (kernel) invalid declaration, it uses unsafe declaration 'NumLean.KernelLang.Host.Jit.Cell.set'
-/
#guard_msgs in
def setCell (c : KernelLang.Host.Jit.Cell) : BaseIO Unit := c.set 0 1

/--
error: (kernel) invalid declaration, it uses unsafe declaration 'NumLean.KernelLang.Host.Jit.resolve'
-/
#guard_msgs in
def resolveOther : IO USize := KernelLang.Host.Jit.resolve "x" .f64 "" "a text"

/--
error: (kernel) invalid declaration, it uses unsafe declaration 'NumLean.KernelLang.memoForImpl'
-/
#guard_msgs in
def memoOther (k : KernelLang.Kernel) : Nat := KernelLang.memoForImpl k 0 fun _ => 1

/--
error: (kernel) invalid declaration, it uses unsafe declaration 'NumLean.KernelLang.memoName'
-/
#guard_msgs in
def nameOther (k : KernelLang.Kernel) : KernelLang.Kernel := KernelLang.memoName k "x"

-- the name depends on what ran before: a safe constant that read it would have two values
/--
error: (kernel) invalid declaration, it uses unsafe declaration 'NumLean.KernelLang.Kernel.memoNameOf'
-/
#guard_msgs in
def readName (k : KernelLang.Kernel) : String := k.memoNameOf

/--
error: (kernel) invalid declaration, it uses unsafe declaration 'NumLean.KernelLang.Host.Jit.bodyOf'
-/
#guard_msgs in
def callAny : USize := KernelLang.Host.Jit.bodyOf 4096

/-! ### The registration (`Host/Jit/Register.lean`)

The attack of review 2: an address under the text of a kernel that is not its code would run in every launch of the
kernel, and no axiom would show it. So neither the function that registers, nor what `kernel_precompile` generates, can be
used by a safe declaration. -/

/--
error: (kernel) invalid declaration, it uses unsafe declaration 'NumLean.KernelLang.Host.Jit.registerText'
-/
#guard_msgs in
def registerOther : UInt8 := KernelLang.Host.Jit.registerText "a key" "" "a text" 4096

kernel_precompile KernelLang.updN .mul 1 at Float64

open Lean Elab Command in
/-- The declarations that `kernel_precompile` added to this module, and whether each that takes or has an address is
`unsafe`. -/
def generated : CommandElabM (List Name) := do
  let env ← getEnv
  let mut out := []
  for (n, ci) in env.constants.map₂.toList do
    if (n.toString.splitOn "jitEntry_").length > 1 && !n.isInternal then
      unless ci.isUnsafe do throwError "`{n}`, generated by `kernel_precompile`, is safe"
      out := n :: out
  return out

run_cmd do
  let names ← generated
  unless names.length ≥ 6 do throwError "`kernel_precompile` generated {names}"
  let some r := names.find? (·.getString! == "registered") | throwError "no registration among {names}"
  let some a := names.find? (·.getString! == "addr") | throwError "no address among {names}"
  -- a safe declaration that uses one of them is refused by the kernel of Lean
  for (n, ty, e) in [(`useRegistered, Lean.mkConst ``UInt8, Lean.mkConst r),
      (`useAddr, Lean.mkConst ``USize, Lean.mkApp (Lean.mkConst a) (Lean.mkConst ``Unit.unit))] do
    let d := Lean.Declaration.defnDecl (Lean.mkDefinitionValEx n [] ty e .opaque .safe [n])
    let refused := match (← Lean.getEnv).toKernelEnv.addDecl (← Lean.getOptions) d with
      | .ok _ => false
      | .error _ => true
    unless refused do throwError "a safe declaration uses `{e}`"

/-! ### The attribute -/

variable {R Rs : Type} [RealModelOps R Rs]

/-- A generic per-element kernel, elaborated without the attribute. -/
def late {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] + x[i]

/--
error: `@[jit_precompile]` on `NumLean.Tests.KernelLang.Host.JitAttacks.late`, which is elaborated already: the attribute is read while the body is elaborated, so it must be written on the declaration itself
-/
#guard_msgs in
attribute [jit_precompile Float64] late

/--
error: `@[jit_precompile]`: the host scalars are `Float32` and `Float64`, not `UInt8`
-/
#guard_msgs in
@[jit_precompile UInt8]
def wrongScalar {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] + x[i]

/-! ### The linter -/

/--
warning: `Tensor.ofFnK` in `NumLean.Tests.KernelLang.Host.JitAttacks.unannotated` launches the kernel language at a scalar that is a variable without code precompiled at the host scalars: at `Float32` and `Float64` its first launch compiles it (the JIT). Precompile it with `@[jit_precompile Float32, Float64]` on the declaration, or justify it with `set_option linter.numlean.jitSites false in`
-/
#guard_msgs in
set_option linter.numlean.jitSites true in
def unannotated {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i]

#guard_msgs in
set_option linter.numlean.jitSites true in
@[jit_precompile Float64, Float32]
def annotated {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i]


/-! ### At run time: the logical value

A model whose `mul` adds (`weirdModel`, without the certificate, the only one safe code can make) runs the paths of
the host that read the certificate and gets the value of the logic, `3 + 3`: the launch through the host's
`KernelOps` (a generic `Tensor.ofFnK` without the attribute), a generic call site of `@[jit_precompile]`, and a
generic `Tensor.map` (above the floor of the maps). The same functions at NumLean's instances give `3 * 3`, by the
compiled code. A concrete `Tensor.ofFnK` in a context whose `ROps Float` is that one is refused (`sqConcreteW`); a
concrete `Tensor.map` there has no `TensorKernelOps` to run with but the model's. -/

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

set_option linter.numlean.jitSites false in
/-- `x * x`, a generic `Tensor.ofFnK` without the attribute: the launch through the host's `KernelOps`. -/
def sqPlain {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i]

/-- `x * x`, a generic `Tensor.ofFnK` precompiled at the host scalars. -/
@[jit_precompile Float64, Float32]
def sqAnnotated {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i]

/-- `x * x`, a generic `Tensor.map`: the instance of `TensorKernelOps` of the model (at `Float32`, `Float64`, NumLean's
holds the certificate, `Host.Jit.mapB`). -/
def sqMapG {n : Nat} (x : R^[n]) : R^[n] := x.map fun v => v * v

end Generic

section WeirdRun
attribute [local instance 100000] weirdROps

/-- The model of the review's probe without the certificate (`HasHostScalar` with its default, `none`). -/
@[instance_reducible] def weirdModel : RealModelOps Float (Buffer Float) where
  toTensorRingOps := @instTensorRingOpsOfArrayType _ _ _ _ weirdROps.toRCOps.toRingOps _
  toHasHostScalar := {}
  toTensorKernelOps := instTensorKernelOpsBuffer
  toAxpy := inferInstance
  SmallRep := fun s => SmallTensor Float s
  toSmallTensorOps := inferInstance

-- A concrete `Tensor.ofFnK` with the `ROps Float` whose `mul` adds: refused (before the review it compiled the C of
-- `x * x` here).
/--
error: could not synthesize default value for parameter 'c' using tactics
---
error: compile_ofFn: the instances `ROps`, `ArrayType`, `HasDefaultFlatRepr` of this `Tensor.ofFnK` at `Float` are not NumLean's: the compiled code computes IEEE arithmetic on the bytes of the buffers, so it is not certified for them (`Host.Attr.hostInstancesOK`). Use `Tensor.ofFn`.
-/
#guard_msgs in
def sqConcreteW {n : Nat} (x : Float^[n]) : Float^[n] := Tensor.ofFnK fun i => x[i] * x[i]

end WeirdRun

/-- A concrete `Tensor.ofFnK` at NumLean's instances. -/
def sqConcrete {n : Nat} (x : Float^[n]) : Float^[n] := Tensor.ofFnK fun i => x[i] * x[i]

/-- A concrete `Tensor.map` at NumLean's instances. -/
def sqMap {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v * v

/-- Fails unless `v` is `want`. -/
def expect (what : String) (v want : Float) : IO Unit := do
  IO.println s!"jit attacks: {what}: {v}"
  unless v == want do throw <| IO.userError s!"jit attacks: {what} is {v}, the logic says {want}"

/-- **The group**: each path at the weird model gives the logical `6`, at NumLean's instances `9`. -/
def run : IO Unit := do
  let x : Float^[5000] := Tensor.replicate 3.0
  let e0 (y : Float^[5000]) : Float := y[(0 : Fin 5000)]
  -- the weird model: the logic is `3 + 3`
  expect "host KernelOps, weird model" (e0 (@sqPlain Float (Buffer Float) weirdModel 5000 x)) 6.0
  expect "jit_precompile site, weird model" (e0 (@sqAnnotated Float (Buffer Float) weirdModel 5000 x)) 6.0
  expect "generic map, weird model" (e0 (@sqMapG Float (Buffer Float) weirdModel 5000 x)) 6.0
  -- NumLean's instances: `3 * 3`, by the compiled code
  expect "host KernelOps, Float" (e0 (sqPlain x)) 9.0
  expect "jit_precompile site, Float" (e0 (sqAnnotated x)) 9.0
  expect "concrete ofFnK, Float" (e0 (sqConcrete x)) 9.0
  expect "concrete map, Float" (e0 (sqMap x)) 9.0
  expect "generic map, Float" (e0 (sqMapG x)) 9.0

end NumLean.Tests.KernelLang.Host.JitAttacks
