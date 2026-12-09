/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
Diamond tests for the tensor algebra of the float scalars.

The instances `TensorRingOps (Buffer Float64) Float64` and `TensorRingOps (Buffer Float32) Float32` are the
dispatch `KernelLang.Host.tensorRingOpsAuto64`, `tensorRingOpsAuto32` between the generic loops and the compiled
kernels (`NumLean/Kernel/Host/Auto.lean`). They are the only instances at the floats: the generic loops `instTensorRingOpsOfArrayType` are a definition,
not an instance, so a module below the dispatch in the import order finds no instance (an error), never another
structure. The dispatch and the generic loops are not equal (the compiled kernels fuse and reorder), so a
declaration of the library must not name the generic structure at a float either. Here:

* the instance found by instance search, the parent of `RealModelOps`, and the structure that the rounding
  instance `LawfulRoundingTensorRingOps` is about are one structure, at `with_reducible_and_instances rfl`, for
  both scalars;
* no declaration of the library, in its type or in its value, contains the generic structure at `Buffer Float64`
  or `Buffer Float32` (a scan of the environment). A file that names the generic structure at a float on purpose
  (to test the generic loops) is a test or a benchmark, not a module of `NumLean/`;
* for the complex scalars the instance is the generic one under a name, the same in every module, and the model
  takes it.
-/

namespace NumLean.Tests.FloatTensorRingOpsDiamonds

open NumLean

/-! ## `Float64` -/

section Float64

/-- Instance search finds the dispatch. -/
example : (inferInstance : TensorRingOps (Buffer Float64) Float64) = KernelLang.Host.tensorRingOpsAuto64 := by
  with_reducible_and_instances rfl

/-- The parent of the model is the instance. -/
example : (RealModelOps.toTensorRingOps (R := Float64) : TensorRingOps (Buffer Float64) Float64) =
    KernelLang.Host.tensorRingOpsAuto64 := by
  with_reducible_and_instances rfl

example : (RealModelOps.toTensorRingOps (R := Float64) : TensorRingOps (Buffer Float64) Float64) =
    (inferInstance : TensorRingOps (Buffer Float64) Float64) := by
  with_reducible_and_instances rfl

/-- The rounding instance is about the dispatch, the instance and the parent of the model. -/
example : @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _ KernelLang.Host.tensorRingOpsAuto64 := by
  with_reducible_and_instances exact inferInstance

example : @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _
    (RealModelOps.toTensorRingOps (R := Float64)) := by
  with_reducible_and_instances exact inferInstance

example : @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _
    (inferInstance : TensorRingOps (Buffer Float64) Float64) := by
  with_reducible_and_instances exact inferInstance

example : (inferInstance : LawfulRoundingTensorRingOps (Buffer Float64) Float64) =
    KernelLang.Host.Lemmas.lawfulRoundingTensorRingOpsAuto64 := rfl

end Float64

/-! ## `Float32` -/

section Float32

example : (inferInstance : TensorRingOps (Buffer Float32) Float32) = KernelLang.Host.tensorRingOpsAuto32 := by
  with_reducible_and_instances rfl

example : (RealModelOps.toTensorRingOps (R := Float32) : TensorRingOps (Buffer Float32) Float32) =
    KernelLang.Host.tensorRingOpsAuto32 := by
  with_reducible_and_instances rfl

example : (RealModelOps.toTensorRingOps (R := Float32) : TensorRingOps (Buffer Float32) Float32) =
    (inferInstance : TensorRingOps (Buffer Float32) Float32) := by
  with_reducible_and_instances rfl

example : @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _ KernelLang.Host.tensorRingOpsAuto32 := by
  with_reducible_and_instances exact inferInstance

example : @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _
    (RealModelOps.toTensorRingOps (R := Float32)) := by
  with_reducible_and_instances exact inferInstance

example : @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _
    (inferInstance : TensorRingOps (Buffer Float32) Float32) := by
  with_reducible_and_instances exact inferInstance

example : (inferInstance : LawfulRoundingTensorRingOps (Buffer Float32) Float32) =
    KernelLang.Host.Lemmas.lawfulRoundingTensorRingOpsAuto32 := rfl

end Float32

/-! ## The complex scalars: one instance in every module, the generic one under a name -/

section Complex

example : (inferInstance : TensorRingOps (Buffer Complex64) Complex64) = instTensorRingOpsBufferComplex64 := by
  with_reducible rfl
example : (inferInstance : TensorRingOps (Buffer Complex32) Complex32) = instTensorRingOpsBufferComplex32 := by
  with_reducible rfl
example : (inferInstance : TensorRingOps (Buffer Complex64) Complex64) = instTensorRingOpsOfArrayType := by
  with_reducible_and_instances rfl
example : (inferInstance : TensorRingOps (Buffer Complex32) Complex32) = instTensorRingOpsOfArrayType := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toTensorRingOps (R := Float64) (K := Complex64) :
    TensorRingOps (Buffer Complex64) Complex64) = instTensorRingOpsBufferComplex64 := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toTensorRingOps (R := Float32) (K := Complex32) :
    TensorRingOps (Buffer Complex32) Complex32) = instTensorRingOpsBufferComplex32 := by
  with_reducible_and_instances rfl
example : @LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 Float64 _ _ _ _ _
    instTensorRingOpsBufferComplex64 := by
  with_reducible_and_instances exact inferInstance
example : @LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 Float32 _ _ _ _ _
    instTensorRingOpsBufferComplex32 := by
  with_reducible_and_instances exact inferInstance

/-- The code that runs for the two instances is the dispatch (`@[csimp]`). -/
example : @instTensorRingOpsBufferComplex64 = @KernelLang.Host.Cx.tensorRingOpsAuto64 :=
  NumLean.Lemmas.instTensorRingOpsBufferComplex64_eq_code
example : @instTensorRingOpsBufferComplex32 = @KernelLang.Host.Cx.tensorRingOpsAuto32 :=
  NumLean.Lemmas.instTensorRingOpsBufferComplex32_eq_code

end Complex

/-! ## No declaration of the library uses the generic instance at a float -/

section Scan

open Lean Meta

/-- Whether `e` is `Float` or `Float32` up to reducible unfolding (`Float64` is an abbreviation of `Float`). -/
meta def isFloatScalar (e : Expr) : MetaM Bool := do
  let e ← whnfR e
  return e.isConstOf ``Float || e.isConstOf ``Float32

/-- Whether `e` contains `@instTensorRingOpsOfArrayType Ks K …` with `K` a float scalar. -/
meta def usesGenericAtFloat (e : Expr) : MetaM Bool := do
  unless (e.foldConsts false fun n acc => acc || n == ``NumLean.instTensorRingOpsOfArrayType) do return false
  let found ← IO.mkRef false
  Lean.Expr.forEach' e fun sub => do
    if sub.isAppOf ``NumLean.instTensorRingOpsOfArrayType && sub.getAppNumArgs ≥ 2 then
      let K := sub.getAppArgs[1]!
      if !K.hasLooseBVars then
        if (← isFloatScalar K) then found.set true
    return true
  found.get

/-- The declarations of the modules `NumLean.*` whose type or (visible) value uses the generic instance at a
float scalar. -/
meta def genericAtFloat : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for (c, ci) in env.constants.map₁.fold (fun acc c ci => acc.push (c, ci)) #[] do
    let some idx := env.getModuleIdxFor? c | continue
    unless (env.header.moduleNames[idx.toNat]!).getRoot == `NumLean do continue
    let inValue ← match ci.value? (allowOpaque := true) with
      | some v => usesGenericAtFloat v
      | none => pure false
    if inValue || (← usesGenericAtFloat ci.type) then out := out.push c
  return out.qsort Name.lt

/-- The scan finds a use when there is one. -/
@[instance_reducible] def probe : TensorRingOps (Buffer Float64) Float64 := instTensorRingOpsOfArrayType

/-- info: true -/
#guard_msgs in
#eval show MetaM Bool from do usesGenericAtFloat (← getConstInfo ``probe).value!

/-- info: #[] -/
#guard_msgs in
#eval genericAtFloat

end Scan

end NumLean.Tests.FloatTensorRingOpsDiamonds
