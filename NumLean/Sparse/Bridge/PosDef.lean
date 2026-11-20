module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import NumLean.Sparse.Bridge.Matrix

/-!
# A sparse matrix as a Mathlib matrix: the facts at `ℝ`

Statements against Mathlib's `dotProduct` (`⬝ᵥ`) of `Tensor.linearEquivFun x`, for `CsrMatrix` and
`CscMatrix` with scalar entries, in terms of the matrix `Tensor.matrixEquiv (toDense A)`:

* `dotProduct_matVecMul_eq_sum`: `xᵀ (A y) = ∑ i, ∑ j, x[i] * A[i, j] * y[j]`, for a commutative ring;
* at `ℝ`, `isHermitian_of_isSymmetric`: a symmetric `A` has a Hermitian matrix;
* `dotProduct_matVecMul_comm`: if the matrix is Hermitian, `A *ᵥ ·` is symmetric for `dotProduct`, which is
  the symmetry of `matVecMulLinearMap` (`coe_matVecMulLinearMap`);
* `dotProduct_matVecMul_pos`: if the matrix is positive definite, `0 < xᵀ (A x)` for `x ≠ 0`;
* `diagonal_pos`: if the matrix is positive definite, `0 < A.diagonal[i]`.
-/

@[expose] public section

namespace NumLean

universe v

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [CommRing R] [Star R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type v} {nI : Nat} [IndexType I nI]

namespace CsrMatrix

/-- `xᵀ (A y)` is `∑ i, ∑ j, x[i] * A[i, j] * y[j]`. -/
theorem Lemmas.dotProduct_matVecMul_eq_sum [Fintype I] (A : CsrMatrix R I I) (x y : Tensor R I) :
    Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (A *ᵥ y) =
      ∑ i : I, ∑ j : I, x[i] * A[i, j] * y[j] := by
  rw [Lemmas.matrixEquiv_mulVec]
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

section Real

variable [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- A symmetric `A` has a Hermitian matrix. -/
theorem Lemmas.isHermitian_of_isSymmetric (A : CsrMatrix ℝ I I) (h : A.IsSymmetric) :
    (Tensor.matrixEquiv (toDense A)).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 ((Lemmas.isSymmetric_iff_isSymm A).1 h)

/-- The symmetry of `matVecMulLinearMap` (`Lemmas.coe_matVecMulLinearMap`) for `dotProduct`:
`(A x) · y = x · (A y)`
when the matrix of `A` is Hermitian. -/
theorem Lemmas.dotProduct_matVecMul_comm [Fintype I] (A : CsrMatrix ℝ I I)
    (h : (Tensor.matrixEquiv (toDense A)).IsHermitian) (x y : Tensor ℝ I) :
    Tensor.linearEquivFun (A *ᵥ x) ⬝ᵥ Tensor.linearEquivFun y =
      Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (A *ᵥ y) := by
  have hT : (Tensor.matrixEquiv (toDense A)).transpose = Tensor.matrixEquiv (toDense A) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact h.eq
  rw [Lemmas.matrixEquiv_mulVec, Lemmas.matrixEquiv_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  rw [← Matrix.vecMul_transpose, hT]

/-- A positive definite matrix of `A` gives a positive form: `0 < xᵀ (A x)` for `x ≠ 0`. -/
theorem Lemmas.dotProduct_matVecMul_pos [Fintype I] (A : CsrMatrix ℝ I I)
    (h : (Tensor.matrixEquiv (toDense A)).PosDef) (x : Tensor ℝ I) (hx : x ≠ 0) :
    0 < Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (A *ᵥ x) := by
  rw [Lemmas.matrixEquiv_mulVec]
  simpa using h.dotProduct_mulVec_pos (by simpa [Tensor.linearEquivFun.map_eq_zero_iff] using hx)

/-- A positive definite matrix of `A` has a positive diagonal. -/
theorem Lemmas.diagonal_pos (A : CsrMatrix ℝ I I) (h : (Tensor.matrixEquiv (toDense A)).PosDef) (i : I) :
    0 < A.diagonal[i] := by
  rw [Lemmas.getElem_diagonal, ← Lemmas.matrixEquiv_toDense_apply]
  exact h.diag_pos

end Real

end CsrMatrix

namespace CscMatrix

/-- `xᵀ (A y)` is `∑ i, ∑ j, x[i] * A[i, j] * y[j]`. -/
theorem Lemmas.dotProduct_matVecMul_eq_sum [Fintype I] (A : CscMatrix R I I) (x y : Tensor R I) :
    Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (A *ᵥ y) =
      ∑ i : I, ∑ j : I, x[i] * A[i, j] * y[j] := by
  rw [Lemmas.matrixEquiv_mulVec]
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

section Real

variable [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- A symmetric `A` has a Hermitian matrix. -/
theorem Lemmas.isHermitian_of_isSymmetric (A : CscMatrix ℝ I I) (h : A.IsSymmetric) :
    (Tensor.matrixEquiv (toDense A)).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 ((Lemmas.isSymmetric_iff_isSymm A).1 h)

/-- The symmetry of `matVecMulLinearMap` (`Lemmas.coe_matVecMulLinearMap`) for `dotProduct`:
`(A x) · y = x · (A y)`
when the matrix of `A` is Hermitian. -/
theorem Lemmas.dotProduct_matVecMul_comm [Fintype I] (A : CscMatrix ℝ I I)
    (h : (Tensor.matrixEquiv (toDense A)).IsHermitian) (x y : Tensor ℝ I) :
    Tensor.linearEquivFun (A *ᵥ x) ⬝ᵥ Tensor.linearEquivFun y =
      Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (A *ᵥ y) := by
  have hT : (Tensor.matrixEquiv (toDense A)).transpose = Tensor.matrixEquiv (toDense A) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact h.eq
  rw [Lemmas.matrixEquiv_mulVec, Lemmas.matrixEquiv_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  rw [← Matrix.vecMul_transpose, hT]

/-- A positive definite matrix of `A` gives a positive form: `0 < xᵀ (A x)` for `x ≠ 0`. -/
theorem Lemmas.dotProduct_matVecMul_pos [Fintype I] (A : CscMatrix ℝ I I)
    (h : (Tensor.matrixEquiv (toDense A)).PosDef) (x : Tensor ℝ I) (hx : x ≠ 0) :
    0 < Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun (A *ᵥ x) := by
  rw [Lemmas.matrixEquiv_mulVec]
  simpa using h.dotProduct_mulVec_pos (by simpa [Tensor.linearEquivFun.map_eq_zero_iff] using hx)

/-- A positive definite matrix of `A` has a positive diagonal. -/
theorem Lemmas.diagonal_pos (A : CscMatrix ℝ I I) (h : (Tensor.matrixEquiv (toDense A)).PosDef) (i : I) :
    0 < A.diagonal[i] := by
  rw [Lemmas.getElem_diagonal, ← Lemmas.matrixEquiv_toDense_apply]
  exact h.diag_pos

end Real

end CscMatrix

end NumLean
