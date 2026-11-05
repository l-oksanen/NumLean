module

public import NumLean
public import Tests.ExactnessAxioms

@[expose] public section

/-!
# Axiom guards for the `STensor` laws

`#guard_axioms` (`Tests/ExactnessAxioms.lean`) fails the build if one of the constants does not
exist or depends on a postulate other than `propext`, `Classical.choice` and `Quot.sound`, and is
silent on success. These guards pin the foundations of Phase 2 of `ai/notes/stensor_v2_plan.md`, so
that renaming or removing one of them is an error here: the unrolled sums, the component laws of
the operations, the Mathlib images and the exact contraction laws, the determinant and the inverse,
and the ℝ specifications.
-/

namespace NumLean.Tests.STensorAxioms

/-! ### Sums and component laws -/

#guard_axioms NumLean.STensor.unrolledSum_eq_sum
  NumLean.STensor.unrolledAltSum_eq_sum
  NumLean.STensor.getElem_set
  NumLean.STensor.getElem_set_self
  NumLean.STensor.getElem_set_of_ne
  NumLean.STensor.getElem_set_ix1
  NumLean.STensor.getElem_set_ix2
  NumLean.STensor.getElem_outer
  NumLean.STensor.getElem_transpose
  NumLean.STensor.getElem_matVecMul
  NumLean.STensor.getElem_matMul

/-! ### The Mathlib images and the exact contraction laws -/

#guard_axioms NumLean.STensor.equivFun
  NumLean.STensor.instAddCommGroup
  NumLean.STensor.instModule
  NumLean.STensor.linearEquivFun
  NumLean.STensor.vecEquiv
  NumLean.STensor.matrixEquiv
  NumLean.STensor.matrixEquiv_transpose
  NumLean.STensor.matrixEquiv_outer
  NumLean.STensor.dot_eq_sum
  NumLean.STensor.dot_eq_dotProduct
  NumLean.STensor.getElem_matVecMul_eq_sum
  NumLean.STensor.matrixEquiv_mulVec
  NumLean.STensor.getElem_matMul_eq_sum
  NumLean.STensor.matrixEquiv_mul
  NumLean.STensor.trace_eq_trace
  NumLean.STensor.ddot_eq_sum
  NumLean.STensor.ddot_eq_trace

/-! ### Determinant and inverse -/

#guard_axioms NumLean.STensor.detFn_eq_det
  NumLean.STensor.det_eq_det
  NumLean.STensor.matrixEquiv_inv
  NumLean.STensor.matrixEquiv_matMul_inv
  NumLean.STensor.matrixEquiv_inv_matMul

/-! ### The ℝ specifications -/

#guard_axioms NumLean.STensor.toEuclidean_apply
  NumLean.STensor.dot_real
  NumLean.STensor.matrixEquiv_mulVec_real
  NumLean.STensor.matrixEquiv_mul_real
  NumLean.STensor.trace_real
  NumLean.STensor.det_real
  NumLean.STensor.matrixEquiv_inv_real
  NumLean.STensor.matrixEquiv_matMul_inv_real
  NumLean.STensor.matrixEquiv_inv_matMul_real
  NumLean.STensor.isUnit_matrixEquiv_real
  NumLean.STensor.inner_real
  NumLean.STensor.norm_real
  NumLean.STensor.rnorm_real

/-! ### Phase 1 of `ai/notes/geometry_gaps_plan.md`: cross, permanent, elementwise, exact scalars -/

#guard_axioms Matrix.permanent_succ_row_zero
  NumLean.STensor.perm_eq_permanent
  NumLean.STensor.perm_eq_sum_prod

#guard_axioms NumLean.STensor.getElem_min
  NumLean.STensor.getElem_max
  NumLean.STensor.getElem_abs
  NumLean.STensor.toReal_getElem_min
  NumLean.STensor.toReal_getElem_max
  NumLean.STensor.toReal_getElem_abs

#guard_axioms NumLean.STensor.cofactorFn_eq
  NumLean.STensor.dot_cross
  NumLean.STensor.dot_cross_row
  NumLean.STensor.vecEquiv_cross₃
  NumLean.STensor.cross₃_eq_cross

#guard_axioms NumLean.STensor.packedOps
  NumLean.STensor.map_det
  NumLean.STensor.map_perm
  NumLean.STensor.map_dot
  NumLean.STensor.map_cross
  NumLean.STensor.toReal_det
  NumLean.STensor.toReal_perm
  NumLean.STensor.toReal_dot
  NumLean.STensor.toReal_cross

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
  NumLean.STensor.unrolledAltSum_induction
  NumLean.IEEEBinary.onGrid_twoProd
  NumLean.InputRange.isValidInput_iff
  NumLean.AdaptiveFloat.within_ofFloat_of_validInput

end NumLean.Tests.STensorAxioms
