/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Rounding.ExactnessAxioms

@[expose] public section

/-!
# Axiom guards for the `SmallTensor` laws

`#guard_axioms` (`Tests/Rounding/ExactnessAxioms.lean`) fails the build if one of the constants does not
exist or depends on a postulate other than `propext`, `Classical.choice` and `Quot.sound`, and is
silent on success. These guards pin the foundations of `SmallTensor`, so
that renaming or removing one of them is an error here: the unrolled sums, the component laws of
the operations, the Mathlib images and the exact contraction laws, the determinant and the inverse,
and the ℝ specifications.
-/

namespace NumLean.Tests.SmallTensorAxioms

/-! ### Sums and component laws -/

#guard_axioms NumLean.SmallTensor.Lemmas.unrolledSum_eq_sum
  NumLean.SmallTensor.Lemmas.unrolledAltSum_eq_sum
  NumLean.SmallTensor.Lemmas.getElem_set
  NumLean.SmallTensor.Lemmas.getElem_set_self
  NumLean.SmallTensor.Lemmas.getElem_set_of_ne
  NumLean.SmallTensor.Lemmas.getElem_set_ix1
  NumLean.SmallTensor.Lemmas.getElem_set_ix2
  NumLean.SmallTensor.Lemmas.getElem_outer
  NumLean.SmallTensor.Lemmas.getElem_transpose
  NumLean.SmallTensor.Lemmas.getElem_matVecMul
  NumLean.SmallTensor.Lemmas.getElem_matMul

/-! ### The Mathlib images and the exact contraction laws -/

#guard_axioms NumLean.SmallTensor.equivFun
  NumLean.SmallTensor.instAddCommGroup
  NumLean.SmallTensor.instModule
  NumLean.SmallTensor.linearEquivFun
  NumLean.SmallTensor.vecEquiv
  NumLean.SmallTensor.matrixEquiv
  NumLean.SmallTensor.Lemmas.matrixEquiv_transpose
  NumLean.SmallTensor.Lemmas.matrixEquiv_outer
  NumLean.SmallTensor.Lemmas.dot_eq_sum
  NumLean.SmallTensor.Lemmas.dot_eq_dotProduct
  NumLean.SmallTensor.Lemmas.getElem_matVecMul_eq_sum
  NumLean.SmallTensor.Lemmas.matrixEquiv_mulVec
  NumLean.SmallTensor.Lemmas.getElem_matMul_eq_sum
  NumLean.SmallTensor.Lemmas.matrixEquiv_mul
  NumLean.SmallTensor.Lemmas.trace_eq_trace
  NumLean.SmallTensor.Lemmas.ddot_eq_sum
  NumLean.SmallTensor.Lemmas.ddot_eq_trace

/-! ### Determinant and inverse -/

#guard_axioms NumLean.SmallTensor.Lemmas.detFn_eq_det
  NumLean.SmallTensor.Lemmas.det_eq_det
  NumLean.SmallTensor.Lemmas.matrixEquiv_inv
  NumLean.SmallTensor.Lemmas.matrixEquiv_matMul_inv
  NumLean.SmallTensor.Lemmas.matrixEquiv_inv_matMul

/-! ### The ℝ specifications -/

#guard_axioms NumLean.SmallTensor.Lemmas.toEuclidean_apply
  NumLean.SmallTensor.Lemmas.dot_real
  NumLean.SmallTensor.Lemmas.matrixEquiv_mulVec_real
  NumLean.SmallTensor.Lemmas.matrixEquiv_mul_real
  NumLean.SmallTensor.Lemmas.trace_real
  NumLean.SmallTensor.Lemmas.det_real
  NumLean.SmallTensor.Lemmas.matrixEquiv_inv_real
  NumLean.SmallTensor.Lemmas.matrixEquiv_matMul_inv_real
  NumLean.SmallTensor.Lemmas.matrixEquiv_inv_matMul_real
  NumLean.SmallTensor.Lemmas.isUnit_matrixEquiv_real
  NumLean.SmallTensor.Lemmas.inner_real
  NumLean.SmallTensor.Lemmas.norm_real
  NumLean.SmallTensor.Lemmas.rnorm_real

/-! ### Cross, permanent, elementwise, exact scalars -/

#guard_axioms Matrix.permanent_succ_row_zero
  NumLean.SmallTensor.Lemmas.perm_eq_permanent
  NumLean.SmallTensor.Lemmas.perm_eq_sum_prod

#guard_axioms NumLean.SmallTensor.Lemmas.getElem_min
  NumLean.SmallTensor.Lemmas.getElem_max
  NumLean.SmallTensor.Lemmas.getElem_abs
  NumLean.SmallTensor.Lemmas.toReal_getElem_min
  NumLean.SmallTensor.Lemmas.toReal_getElem_max
  NumLean.SmallTensor.Lemmas.toReal_getElem_abs

#guard_axioms NumLean.SmallTensor.Lemmas.cofactorFn_eq
  NumLean.SmallTensor.Lemmas.dot_cross
  NumLean.SmallTensor.Lemmas.dot_cross_row
  NumLean.SmallTensor.Lemmas.vecEquiv_cross₃
  NumLean.SmallTensor.Lemmas.cross₃_eq_cross

#guard_axioms NumLean.SmallTensor.packedOps
  NumLean.SmallTensor.Lemmas.map_det
  NumLean.SmallTensor.Lemmas.map_perm
  NumLean.SmallTensor.Lemmas.map_dot
  NumLean.SmallTensor.Lemmas.map_cross
  NumLean.SmallTensor.Lemmas.toReal_det
  NumLean.SmallTensor.Lemmas.toReal_perm
  NumLean.SmallTensor.Lemmas.toReal_dot
  NumLean.SmallTensor.Lemmas.toReal_cross

#guard_axioms NumLean.IEEEBinary.toRat
  NumLean.IEEEBinary.cast_toRat

#guard_axioms NumLean.AdaptiveFloat.Lemmas.grow_spec
  NumLean.AdaptiveFloat.Lemmas.eval_grow
  NumLean.AdaptiveFloat.Lemmas.nonoverlapping_grow
  NumLean.AdaptiveFloat.Lemmas.toList_grow
  NumLean.AdaptiveFloat.Lemmas.sign_eq_sign_eval
  NumLean.AdaptiveFloat.Lemmas.eval_eq_zero_iff
  NumLean.AdaptiveFloat.Lemmas.cast_evalRat
  NumLean.AdaptiveFloat.Lemmas.isNonoverlapping_iff
  NumLean.AdaptiveFloat.Lemmas.eval_ofFloat
  NumLean.AdaptiveFloat.Lemmas.nonoverlapping_ofFloat
  NumLean.Rounding.IsNearestFloat.onGrid
  NumLean.Rounding.IsNearestFloat.belowGrid_of_add
  NumLean.Rounding.Nonoverlapping.sign_sum_append
  NumLean.IEEEBinary.onGrid_twoSum
  NumLean.IEEEBinary.belowGrid_twoSum

#guard_axioms NumLean.AdaptiveFloat.Lemmas.magSum_grow_le
  NumLean.AdaptiveFloat.Lemmas.growAll_spec
  NumLean.AdaptiveFloat.Lemmas.sum_spec
  NumLean.AdaptiveFloat.Lemmas.neg_spec
  NumLean.AdaptiveFloat.Lemmas.sub_spec
  NumLean.AdaptiveFloat.Lemmas.scale_spec
  NumLean.AdaptiveFloat.Lemmas.mul_spec
  NumLean.AdaptiveFloat.Lemmas.foldComps_eq_foldl
  NumLean.AdaptiveFloat.Lemmas.onGrid_grow
  NumLean.AdaptiveFloat.Within.size_le
  NumLean.AdaptiveFloat.Lemmas.detFn_spec
  NumLean.AdaptiveFloat.Lemmas.within_det
  NumLean.AdaptiveFloat.Lemmas.eval_det
  NumLean.AdaptiveFloat.Lemmas.nonoverlapping_det
  NumLean.AdaptiveFloat.Lemmas.sign_det
  NumLean.AdaptiveFloat.Lemmas.size_det_eq_zero_iff
  NumLean.AdaptiveFloat.Lemmas.within_perm
  NumLean.AdaptiveFloat.Lemmas.eval_perm
  NumLean.SmallTensor.Lemmas.unrolledAltSum_induction
  NumLean.IEEEBinary.onGrid_twoProd
  NumLean.InputRange.Lemmas.isValidInput_iff
  NumLean.AdaptiveFloat.Lemmas.within_ofFloat_of_validInput

end NumLean.Tests.SmallTensorAxioms
