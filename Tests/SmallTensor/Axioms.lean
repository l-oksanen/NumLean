module

public import NumLean
public import Tests.Rounding.ExactnessAxioms

@[expose] public section

/-!
# Axiom guards for the `SmallTensor` laws

`#guard_axioms` (`Tests/Rounding/ExactnessAxioms.lean`) fails the build if one of the constants does not
exist or depends on a postulate other than `propext`, `Classical.choice` and `Quot.sound`, and is
silent on success. These guards pin the foundations of Phase 2 of the small-tensor v2 plan in `ai/notes/`, so
that renaming or removing one of them is an error here: the unrolled sums, the component laws of
the operations, the Mathlib images and the exact contraction laws, the determinant and the inverse,
and the ℝ specifications.
-/

namespace NumLean.Tests.SmallTensorAxioms

/-! ### Sums and component laws -/

#guard_axioms NumLean.SmallTensor.unrolledSum_eq_sum
  NumLean.SmallTensor.unrolledAltSum_eq_sum
  NumLean.SmallTensor.getElem_set
  NumLean.SmallTensor.getElem_set_self
  NumLean.SmallTensor.getElem_set_of_ne
  NumLean.SmallTensor.getElem_set_ix1
  NumLean.SmallTensor.getElem_set_ix2
  NumLean.SmallTensor.getElem_outer
  NumLean.SmallTensor.getElem_transpose
  NumLean.SmallTensor.getElem_matVecMul
  NumLean.SmallTensor.getElem_matMul

/-! ### The Mathlib images and the exact contraction laws -/

#guard_axioms NumLean.SmallTensor.equivFun
  NumLean.SmallTensor.instAddCommGroup
  NumLean.SmallTensor.instModule
  NumLean.SmallTensor.linearEquivFun
  NumLean.SmallTensor.vecEquiv
  NumLean.SmallTensor.matrixEquiv
  NumLean.SmallTensor.matrixEquiv_transpose
  NumLean.SmallTensor.matrixEquiv_outer
  NumLean.SmallTensor.dot_eq_sum
  NumLean.SmallTensor.dot_eq_dotProduct
  NumLean.SmallTensor.getElem_matVecMul_eq_sum
  NumLean.SmallTensor.matrixEquiv_mulVec
  NumLean.SmallTensor.getElem_matMul_eq_sum
  NumLean.SmallTensor.matrixEquiv_mul
  NumLean.SmallTensor.trace_eq_trace
  NumLean.SmallTensor.ddot_eq_sum
  NumLean.SmallTensor.ddot_eq_trace

/-! ### Determinant and inverse -/

#guard_axioms NumLean.SmallTensor.detFn_eq_det
  NumLean.SmallTensor.det_eq_det
  NumLean.SmallTensor.matrixEquiv_inv
  NumLean.SmallTensor.matrixEquiv_matMul_inv
  NumLean.SmallTensor.matrixEquiv_inv_matMul

/-! ### The ℝ specifications -/

#guard_axioms NumLean.SmallTensor.toEuclidean_apply
  NumLean.SmallTensor.dot_real
  NumLean.SmallTensor.matrixEquiv_mulVec_real
  NumLean.SmallTensor.matrixEquiv_mul_real
  NumLean.SmallTensor.trace_real
  NumLean.SmallTensor.det_real
  NumLean.SmallTensor.matrixEquiv_inv_real
  NumLean.SmallTensor.matrixEquiv_matMul_inv_real
  NumLean.SmallTensor.matrixEquiv_inv_matMul_real
  NumLean.SmallTensor.isUnit_matrixEquiv_real
  NumLean.SmallTensor.inner_real
  NumLean.SmallTensor.norm_real
  NumLean.SmallTensor.rnorm_real

/-! ### Phase 1 of `ai/notes/geometry_gaps_plan.md`: cross, permanent, elementwise, exact scalars -/

#guard_axioms Matrix.permanent_succ_row_zero
  NumLean.SmallTensor.perm_eq_permanent
  NumLean.SmallTensor.perm_eq_sum_prod

#guard_axioms NumLean.SmallTensor.getElem_min
  NumLean.SmallTensor.getElem_max
  NumLean.SmallTensor.getElem_abs
  NumLean.SmallTensor.toReal_getElem_min
  NumLean.SmallTensor.toReal_getElem_max
  NumLean.SmallTensor.toReal_getElem_abs

#guard_axioms NumLean.SmallTensor.cofactorFn_eq
  NumLean.SmallTensor.dot_cross
  NumLean.SmallTensor.dot_cross_row
  NumLean.SmallTensor.vecEquiv_cross₃
  NumLean.SmallTensor.cross₃_eq_cross

#guard_axioms NumLean.SmallTensor.packedOps
  NumLean.SmallTensor.map_det
  NumLean.SmallTensor.map_perm
  NumLean.SmallTensor.map_dot
  NumLean.SmallTensor.map_cross
  NumLean.SmallTensor.toReal_det
  NumLean.SmallTensor.toReal_perm
  NumLean.SmallTensor.toReal_dot
  NumLean.SmallTensor.toReal_cross

#guard_axioms NumLean.IEEEBinary.toRat
  NumLean.IEEEBinary.cast_toRat

#guard_axioms NumLean.AdaptiveFloat.grow_spec
  NumLean.AdaptiveFloat.eval_grow
  NumLean.AdaptiveFloat.nonoverlapping_grow
  NumLean.AdaptiveFloat.toList_grow
  NumLean.AdaptiveFloat.sign_eq_sign_eval
  NumLean.AdaptiveFloat.eval_eq_zero_iff
  NumLean.AdaptiveFloat.cast_evalRat
  NumLean.AdaptiveFloat.isNonoverlapping_iff
  NumLean.AdaptiveFloat.eval_ofFloat
  NumLean.AdaptiveFloat.nonoverlapping_ofFloat
  NumLean.Rounding.IsNearestFloat.onGrid
  NumLean.Rounding.IsNearestFloat.belowGrid_of_add
  NumLean.Rounding.Nonoverlapping.sign_sum_append
  NumLean.IEEEBinary.onGrid_twoSum
  NumLean.IEEEBinary.belowGrid_twoSum

#guard_axioms NumLean.AdaptiveFloat.magSum_grow_le
  NumLean.AdaptiveFloat.growAll_spec
  NumLean.AdaptiveFloat.sum_spec
  NumLean.AdaptiveFloat.neg_spec
  NumLean.AdaptiveFloat.sub_spec
  NumLean.AdaptiveFloat.scale_spec
  NumLean.AdaptiveFloat.mul_spec
  NumLean.AdaptiveFloat.foldComps_eq_foldl
  NumLean.AdaptiveFloat.onGrid_grow
  NumLean.AdaptiveFloat.Within.size_le
  NumLean.AdaptiveFloat.detFn_spec
  NumLean.AdaptiveFloat.within_det
  NumLean.AdaptiveFloat.eval_det
  NumLean.AdaptiveFloat.nonoverlapping_det
  NumLean.AdaptiveFloat.sign_det
  NumLean.AdaptiveFloat.size_det_eq_zero_iff
  NumLean.AdaptiveFloat.within_perm
  NumLean.AdaptiveFloat.eval_perm
  NumLean.SmallTensor.unrolledAltSum_induction
  NumLean.IEEEBinary.onGrid_twoProd
  NumLean.InputRange.isValidInput_iff
  NumLean.AdaptiveFloat.within_ofFloat_of_validInput

end NumLean.Tests.SmallTensorAxioms
