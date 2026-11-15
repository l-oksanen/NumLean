module

public import NumLean
public import Tests.Rounding.ExactnessAxioms

@[expose] public section

/-!
# Axiom guards for the tensor equivalences

`#guard_axioms` (`Tests/Rounding/ExactnessAxioms.lean`) fails the build if one of the constants does not
exist or depends on a postulate other than `propext`, `Classical.choice` and `Quot.sound`, and is
silent on success. These guards pin the named theorems of C3 Phase 2 of
`ai/notes/tensor_equivalences_plan.md`, so that renaming or removing one of them is an error here:
the bridges between the coordinate maps, the `matrixEquiv` product lemmas, the Euclidean norm
identity, and the inverse of `toRnIsometryEquiv`.
-/

namespace NumLean.Tests.TensorEquivAxioms

/-! ### Bridges between the coordinate maps -/

#guard_axioms NumLean.Tensor.toRealVec_eq_toRn
  NumLean.Tensor.toCn_apply_eq_toRn
  NumLean.Tensor.toRealVec_eq_linearEquivFun
  NumLean.Tensor.toRealMatrix_eq_matrixEquiv
  NumLean.Tensor.toEuclidean_eq_toLp_linearEquivFun
  NumLean.Tensor.linearEquivFun_toEquiv

/-! ### Products through `matrixEquiv` -/

#guard_axioms NumLean.Tensor.matrixEquiv_mulVec
  NumLean.Tensor.matrixEquiv_vecMul
  NumLean.Tensor.matrixEquiv_mul
  NumLean.Tensor.getElem_matVecMul
  NumLean.Tensor.getElem_vecMatMul
  NumLean.Tensor.getElem_matMul

/-! ### The Euclidean norm identity -/

#guard_axioms NumLean.Tensor.euclideanEquiv
  NumLean.Tensor.norm_toEuclidean

/-! ### The storage inverse -/

#guard_axioms NumLean.Tensor.toRnIsometryEquiv
  NumLean.Tensor.toRnIsometryEquiv_symm_apply
  NumLean.Tensor.toRn_fromRn
  NumLean.Tensor.fromRn_toRn

end NumLean.Tests.TensorEquivAxioms
