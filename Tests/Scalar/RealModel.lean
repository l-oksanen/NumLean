/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
Tests for `ℝ` as a library `RealModel`.

Diamond checks between the two ways of obtaining NumLean operations on `ℝ` (through
`RealModelOps ℝ (Array ℝ)`, and through the global Mathlib → Ops instances), and between the
tensor's Mathlib `Module` and its direct `SMul`. No `open scoped NumLean.Bridge`.
-/

namespace NumLean.Tests.RealModel

open NumLean

/-! ## Scalar diamonds -/

section Scalars

-- `inferInstance` resolves through `instRealModelOpsReal` (checked with `#synth`); the other side
-- is the global Mathlib → Ops instance, named explicitly.
example : (inferInstance : RingOps ℝ) = (instRingOpsOfCommRing : RingOps ℝ) := rfl
example : (inferInstance : RingOps ℝ) = (instRingOpsOfCommRing : RingOps ℝ) := by
  with_reducible_and_instances rfl
example : (inferInstance : AddGroupOps ℝ) = (instAddGroupOpsOfAddCommGroup : AddGroupOps ℝ) := rfl
example : (inferInstance : AddGroupOps ℝ) = (instAddGroupOpsOfAddCommGroup : AddGroupOps ℝ) := by
  with_reducible_and_instances rfl
example : (inferInstance : FieldOps ℝ) = (instFieldOpsOfField : FieldOps ℝ) := rfl
example : (inferInstance : FieldOps ℝ) = (instFieldOpsOfField : FieldOps ℝ) := by
  with_reducible_and_instances rfl

example : (inferInstance : SMul ℝ ℝ) = (Algebra.toSMul : SMul ℝ ℝ) := rfl
example : (inferInstance : SMul ℝ ℝ) = (Algebra.toSMul : SMul ℝ ℝ) := by
  with_reducible_and_instances rfl

-- the standalone instance in `Scalar/Real/Storage.lean` vs the parent of `RealModelOps`
example : (inferInstance : HasDefaultFlatRepr ℝ (Array ℝ)) =
    (RealModelOps.toHasDefaultFlatRepr : HasDefaultFlatRepr ℝ (Array ℝ)) := rfl
example : (inferInstance : HasDefaultFlatRepr ℝ (Array ℝ)) =
    (RealModelOps.toHasDefaultFlatRepr : HasDefaultFlatRepr ℝ (Array ℝ)) := by
  with_reducible_and_instances rfl

end Scalars

/-! ## Tensors -/

section Tensors

variable {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

noncomputable example : (inferInstance : Module ℝ (ℝ^[I])).toDistribMulAction.toMulAction.toSMul =
    (Tensor.instSMul : SMul ℝ (ℝ^[I])) := rfl
noncomputable example : (inferInstance : Module ℝ (ℝ^[I])).toDistribMulAction.toMulAction.toSMul =
    (Tensor.instSMul : SMul ℝ (ℝ^[I])) := by
  with_reducible_and_instances rfl

noncomputable example : InnerProductSpace ℝ (ℝ^[I]) := inferInstance
noncomputable example : NormedSpace ℝ (ℝ^[I]) := inferInstance
example : CompleteSpace (ℝ^[I]) := inferInstance
example : LawfulTensorRingOps (Array ℝ) ℝ := inferInstance

noncomputable example : InnerProductSpace ℝ ((ℝ^[J])^[I]) := inferInstance
noncomputable example : NormedSpace ℝ ((ℝ^[J])^[I]) := inferInstance
example : CompleteSpace ((ℝ^[J])^[I]) := inferInstance

noncomputable example : InnerProductSpace ℝ (ℝ^[I × J]) := inferInstance
noncomputable example : NormedSpace ℝ (ℝ^[I × J]) := inferInstance
example : CompleteSpace (ℝ^[I × J]) := inferInstance

example (x : ℝ^[I]) : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x

end Tensors

/-! ## `Axpy R R` is a parent of `RealModelOps` -/

section AxpyParent

section Abstract
variable {R : Type} {Rs : Type} [RealModelOps R Rs]

set_option maxHeartbeats 1800 in
#synth Axpy R R

set_option maxHeartbeats 1800 in
example : Axpy R R := inferInstance
end Abstract

example : (RealModelOps.toAxpy : Axpy Float Float) = instAxpyFloat64 := by
  with_reducible_and_instances rfl
example : (inferInstance : Axpy Float Float) = instAxpyFloat64 := by
  with_reducible_and_instances rfl
example : (RealModelOps.toAxpy : Axpy ℝ ℝ) = instAxpyReal := by
  with_reducible_and_instances rfl
example : (inferInstance : Axpy ℝ ℝ) = instAxpyReal := by
  with_reducible_and_instances rfl

example : (RealModelOps.toAxpy : Axpy Float32 Float32) = instAxpyFloat32 := by
  with_reducible_and_instances rfl
example : (inferInstance : Axpy Float32 Float32) = instAxpyFloat32 := by
  with_reducible_and_instances rfl
example : (inferInstance : HasDefaultFlatRepr Float32 (Buffer Float32)) =
    RealModelOps.toHasDefaultFlatRepr := by
  with_reducible_and_instances rfl
example : LawfulAxpy ℂ ℂ := inferInstance

end AxpyParent

/-! ## Instances on `Tensor R (Fin 10)` for a generic real model -/

section GenericModel

variable {R Rs} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

example : AddGroupOps (Tensor R (Fin 10)) := by infer_instance

example : SMul R (Tensor R (Fin 10)) := by infer_instance

open scoped Bridge in
example : AddGroup (Tensor R (Fin 10 × Fin 10)) := by infer_instance

open scoped Bridge in
noncomputable
example : NormedAddCommGroup (Tensor R (Fin 10)) := by infer_instance

open scoped Bridge in
noncomputable
example : NormedSpace R (Tensor R (Fin 10)) := by infer_instance

open scoped Bridge in
noncomputable
example : NormedAddCommGroup R := by infer_instance

end GenericModel

end NumLean.Tests.RealModel
