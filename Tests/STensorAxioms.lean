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

#guard_axioms NumLean.STensor.toVec_injective
  NumLean.STensor.toMatrix_injective
  NumLean.STensor.toVec_add
  NumLean.STensor.toVec_sub
  NumLean.STensor.toVec_neg
  NumLean.STensor.toVec_smul
  NumLean.STensor.toVec_zero
  NumLean.STensor.toMatrix_add
  NumLean.STensor.toMatrix_sub
  NumLean.STensor.toMatrix_neg
  NumLean.STensor.toMatrix_smul
  NumLean.STensor.toMatrix_zero
  NumLean.STensor.toMatrix_transpose
  NumLean.STensor.toMatrix_outer
  NumLean.STensor.dot_eq_sum
  NumLean.STensor.dot_eq_dotProduct
  NumLean.STensor.getElem_matVecMul_eq_sum
  NumLean.STensor.toVec_matVecMul
  NumLean.STensor.getElem_matMul_eq_sum
  NumLean.STensor.toMatrix_matMul
  NumLean.STensor.trace_eq_trace
  NumLean.STensor.ddot_eq_sum
  NumLean.STensor.ddot_eq_trace

/-! ### Determinant and inverse -/

#guard_axioms NumLean.STensor.detFn_eq_det
  NumLean.STensor.det_eq_det
  NumLean.STensor.toMatrix_inv
  NumLean.STensor.toMatrix_matMul_inv
  NumLean.STensor.toMatrix_inv_matMul

/-! ### The ℝ specifications -/

#guard_axioms NumLean.STensor.toEuclidean_apply
  NumLean.STensor.dot_real
  NumLean.STensor.toVec_matVecMul_real
  NumLean.STensor.toMatrix_matMul_real
  NumLean.STensor.trace_real
  NumLean.STensor.det_real
  NumLean.STensor.toMatrix_inv_real
  NumLean.STensor.toMatrix_matMul_inv_real
  NumLean.STensor.toMatrix_inv_matMul_real
  NumLean.STensor.isUnit_toMatrix_real
  NumLean.STensor.inner_real
  NumLean.STensor.norm_real
  NumLean.STensor.rnorm_real

end NumLean.Tests.STensorAxioms
