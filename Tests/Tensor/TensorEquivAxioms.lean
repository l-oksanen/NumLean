/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Rounding.ExactnessAxioms

@[expose] public section

/-!
# Axiom guards for the tensor equivalences

`#guard_axioms` (`Tests/Rounding/ExactnessAxioms.lean`) fails the build if one of the constants does not
exist or depends on a postulate other than `propext`, `Classical.choice` and `Quot.sound`, and is
silent on success. These guards pin the named theorems of the tensor
equivalences, so that renaming or removing one of them is an error here:
the bridges between the coordinate maps, the `matrixEquiv` product lemmas, the Euclidean norm
identity, and the inverse of `toRnIsometryEquiv`.
-/

namespace NumLean.Tests.TensorEquivAxioms

/-! ### Bridges between the coordinate maps -/

#guard_axioms NumLean.Tensor.Lemmas.toRealVec_eq_toRn
  NumLean.Tensor.Lemmas.toCn_apply_eq_toRn
  NumLean.Tensor.Lemmas.toRealVec_eq_linearEquivFun
  NumLean.Tensor.Lemmas.toRealMatrix_eq_matrixEquiv
  NumLean.Tensor.Lemmas.toEuclidean_eq_toLp_linearEquivFun
  NumLean.Tensor.Lemmas.linearEquivFun_toEquiv

/-! ### Products through `matrixEquiv` -/

#guard_axioms NumLean.Tensor.Lemmas.matrixEquiv_mulVec
  NumLean.Tensor.Lemmas.matrixEquiv_vecMul
  NumLean.Tensor.Lemmas.matrixEquiv_mul
  NumLean.Tensor.Lemmas.getElem_matVecMul
  NumLean.Tensor.Lemmas.getElem_vecMatMul
  NumLean.Tensor.Lemmas.getElem_matMul

/-! ### The Euclidean norm identity -/

#guard_axioms NumLean.Tensor.euclideanEquiv
  NumLean.Tensor.Lemmas.norm_toEuclidean

/-! ### The storage inverse -/

#guard_axioms NumLean.Tensor.toRnIsometryEquiv
  NumLean.Tensor.Lemmas.toRnIsometryEquiv_symm_apply
  NumLean.Tensor.Lemmas.toRn_fromRn
  NumLean.Tensor.Lemmas.fromRn_toRn

end NumLean.Tests.TensorEquivAxioms
