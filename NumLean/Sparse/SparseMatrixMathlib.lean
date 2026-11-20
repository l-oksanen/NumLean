module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import NumLean.Sparse.SparseMatrixProduct
public import NumLean.Sparse.SparseMatrixDiagonal
public import NumLean.Sparse.SparseMatrixSubmatrix
public import NumLean.Sparse.SparseVectorLemmas
public import NumLean.Sparse.SparseMatrixSymmetryLemmas
public import NumLean.Sparse.CsrCscConversionLemmas

/-!
# A sparse matrix as a Mathlib matrix

The matrix of a sparse `A : CsrMatrix R I J` (or `CscMatrix R I J`) with scalar entries is
`Tensor.matrixEquiv (toDense A) : Matrix I J R`. This file adds no `toMatrix` definition: `matrixEquiv`
and `Tensor.linearEquivFun` are the bridge, and the theorems below say how the operations of `A` read on it.

* `matrixEquiv_toDense_apply`: the entry `(i, j)` of the matrix is `A[(i, j)]`;
* `matrixEquiv_mulVec`, `matrixEquiv_vecMul`, `matrixEquiv_mul`: the products `A *ᵥ x`, `x *ᵥ A` and
  `A *ᵥ B` are `Matrix.mulVec`, `Matrix.vecMul` and `*` of the matrix (a vector `x` is read as
  `Tensor.linearEquivFun x : J → R`);
* `getElem_matVecMul_eq_sum`, `getElem_vecMatMul_eq_sum`: the entries of the products as sums over all
  indices;
* `matVecMulLinearMap`: `A *ᵥ ·` as an `R`-linear map `Tensor R J →ₗ[R] Tensor R I` (`coe_matVecMulLinearMap`);
* `matrixEquiv_transpose`: the matrix of `A.transpose` is the transpose of the matrix of `A`;
* `linearEquivFun_diagonal`: `A.diagonal` is `Matrix.diag` of the matrix;
* `isSymmetric_iff_isSymm`: `A.IsSymmetric` is `Matrix.IsSymm` of the matrix;
* `matrixEquiv_submatrix`: the matrix of `A.submatrix rows cols` is `Matrix.submatrix` of the matrix of `A`
  along the order embeddings of the selections (`SparseVector.Pattern.orderEmbedding`, `k ↦ rows[k]`,
  strictly increasing). There is no hypothesis: the selections are patterns. At `I = Fin n`, `fromFin` is
  the identity, so the maps are `rows.orderEmbedding` and `cols.orderEmbedding` themselves.

Mathlib's products are written `Matrix.mulVec` and `Matrix.vecMul` rather than `*ᵥ`, because `*ᵥ` is
NumLean's `VMul` here. `Tensor.Lemmas.matrixEquiv_mulVec` etc. are referred to by their full names,
since the local names of the same shape shadow them. The facts at `ℝ` are in
`SparseMatrixMathlibLemmas.lean`. Entries are scalars; block matrices are out of scope.
-/

@[expose] public section

namespace NumLean

universe v w

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [CommRing R] [Star R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type v} {J : Type w} {L : Type}
  {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

namespace SparseVector.Pattern

/-- The positions of the pattern as an order embedding `k ↦ p[k]` (strictly increasing). -/
def orderEmbedding {n : Nat} (p : Pattern n) : Fin p.nnz ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun k => p[k]) fun _ _ h => (SparseVector.Lemmas.Pattern.getElem_lt_getElem_iff p).2 h

end SparseVector.Pattern

namespace SparseVector.Lemmas.Pattern

@[simp] theorem orderEmbedding_apply {n : Nat} (p : SparseVector.Pattern n) (k : Fin p.nnz) :
    p.orderEmbedding k = p[k] := rfl

end SparseVector.Lemmas.Pattern

namespace CsrMatrix

/-- The entry `(i, j)` of the matrix of `A` is `A[(i, j)]`. -/
@[simp] theorem Lemmas.matrixEquiv_toDense_apply (A : CsrMatrix R I J) (i : I) (j : J) :
    Tensor.matrixEquiv (toDense A) i j = A[(i, j)] := by
  rw [Tensor.Lemmas.matrixEquiv_apply]; exact Lemmas.getElem_toDense A i j

/-- `A *ᵥ x` is `Matrix.mulVec` of the matrix of `A`. -/
theorem Lemmas.matrixEquiv_mulVec (A : CsrMatrix R I J) (x : Tensor R J) :
    Tensor.linearEquivFun (A *ᵥ x) = (Tensor.matrixEquiv (toDense A)).mulVec (Tensor.linearEquivFun x) := by
  rw [← Tensor.Lemmas.matrixEquiv_mulVec, Lemmas.toDense_matVecMul]

/-- `x *ᵥ A` is `Matrix.vecMul` of the matrix of `A`. -/
theorem Lemmas.matrixEquiv_vecMul (x : Tensor R I) (A : CsrMatrix R I J) :
    Tensor.linearEquivFun (x *ᵥ A) =
      Matrix.vecMul (Tensor.linearEquivFun x) (Tensor.matrixEquiv (toDense A)) := by
  rw [← Tensor.Lemmas.matrixEquiv_vecMul, Lemmas.vecMatMul_toDense]

/-- `A *ᵥ B` is the matrix product with the matrix of `A`. -/
theorem Lemmas.matrixEquiv_mul (A : CsrMatrix R I J) (B : Tensor R (J × L)) :
    Tensor.matrixEquiv (A *ᵥ B) = Tensor.matrixEquiv (toDense A) * Tensor.matrixEquiv B := by
  rw [← Tensor.Lemmas.matrixEquiv_mul, Lemmas.toDense_matMul]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[(i, j)] * x[j]`. -/
theorem Lemmas.getElem_matVecMul_eq_sum (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[(i, j)] * x[j] := by
  rw [← Lemmas.toDense_matVecMul, Tensor.Lemmas.getElem_matVecMul]
  simp only [Lemmas.getElem_toDense]

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[(i, j)]`. -/
theorem Lemmas.getElem_vecMatMul_eq_sum (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[(i, j)] := by
  rw [← Lemmas.vecMatMul_toDense, Tensor.Lemmas.getElem_vecMatMul]
  simp only [Lemmas.getElem_toDense]

/-- The matrix of the transpose of `A` is the transpose of the matrix of `A`. -/
theorem Lemmas.matrixEquiv_transpose (A : CsrMatrix R I J) :
    Tensor.matrixEquiv (CscMatrix.toDense A.transpose) =
      (Tensor.matrixEquiv (toDense A)).transpose := by
  rw [Lemmas.toDense_transpose, Tensor.Lemmas.matrixEquiv_transpose]


/-- `A.diagonal` is `Matrix.diag` of the matrix of `A`. -/
theorem Lemmas.linearEquivFun_diagonal (A : CsrMatrix R I I) :
    Tensor.linearEquivFun A.diagonal = Matrix.diag (Tensor.matrixEquiv (toDense A)) := by
  funext i
  simp [Lemmas.getElem_diagonal]

/-- `A.IsSymmetric` is `Matrix.IsSymm` of the matrix of `A`. -/
theorem Lemmas.isSymmetric_iff_isSymm (A : CsrMatrix R I I) :
    A.IsSymmetric ↔ (Tensor.matrixEquiv (toDense A)).IsSymm := by
  rw [Lemmas.isSymmetric_iff_toDense, Matrix.IsSymm, ← Lemmas.matrixEquiv_transpose,
    (Tensor.matrixEquiv (X := R)).injective.eq_iff]

/-- The matrix of `A.submatrix rows cols` is `Matrix.submatrix` of the matrix of `A` along the order
embeddings of the selections. -/
theorem Lemmas.matrixEquiv_submatrix (A : CsrMatrix R I J) (rows : SparseVector.Pattern nI)
    (cols : SparseVector.Pattern nJ) :
    Tensor.matrixEquiv (toDense (A.submatrix rows cols)) =
      (Tensor.matrixEquiv (toDense A)).submatrix (fun i => (fromFin (rows.orderEmbedding i) : I))
        (fun j => (fromFin (cols.orderEmbedding j) : J)) := by
  ext i j
  rw [Lemmas.matrixEquiv_toDense_apply, Matrix.submatrix_apply, Lemmas.matrixEquiv_toDense_apply, Lemmas.getElem_submatrix]
  rfl

/-- The product `A *ᵥ ·` as an `R`-linear map. -/
def matVecMulLinearMap (A : CsrMatrix R I J) : Tensor R J →ₗ[R] Tensor R I where
  toFun x := A *ᵥ x
  map_add' x y := Tensor.linearEquivFun.injective (by
    simp only [Lemmas.matrixEquiv_mulVec, map_add, Matrix.mulVec_add])
  map_smul' c x := Tensor.linearEquivFun.injective (by
    simp only [Lemmas.matrixEquiv_mulVec, map_smul, Matrix.mulVec_smul, RingHom.id_apply])

@[simp] theorem Lemmas.coe_matVecMulLinearMap (A : CsrMatrix R I J) :
    ⇑A.matVecMulLinearMap = (A *ᵥ ·) := rfl

end CsrMatrix

namespace CscMatrix

/-- The entry `(i, j)` of the matrix of `A` is `A[(i, j)]`. -/
@[simp] theorem Lemmas.matrixEquiv_toDense_apply (A : CscMatrix R I J) (i : I) (j : J) :
    Tensor.matrixEquiv (toDense A) i j = A[(i, j)] := by
  rw [Tensor.Lemmas.matrixEquiv_apply]; exact Lemmas.getElem_toDense A i j

/-- `A *ᵥ x` is `Matrix.mulVec` of the matrix of `A`. -/
theorem Lemmas.matrixEquiv_mulVec (A : CscMatrix R I J) (x : Tensor R J) :
    Tensor.linearEquivFun (A *ᵥ x) = (Tensor.matrixEquiv (toDense A)).mulVec (Tensor.linearEquivFun x) := by
  rw [← Tensor.Lemmas.matrixEquiv_mulVec, Lemmas.toDense_matVecMul]

/-- `x *ᵥ A` is `Matrix.vecMul` of the matrix of `A`. -/
theorem Lemmas.matrixEquiv_vecMul (x : Tensor R I) (A : CscMatrix R I J) :
    Tensor.linearEquivFun (x *ᵥ A) =
      Matrix.vecMul (Tensor.linearEquivFun x) (Tensor.matrixEquiv (toDense A)) := by
  rw [← Tensor.Lemmas.matrixEquiv_vecMul, Lemmas.vecMatMul_toDense]

/-- `A *ᵥ B` is the matrix product with the matrix of `A`. -/
theorem Lemmas.matrixEquiv_mul (A : CscMatrix R I J) (B : Tensor R (J × L)) :
    Tensor.matrixEquiv (A *ᵥ B) = Tensor.matrixEquiv (toDense A) * Tensor.matrixEquiv B := by
  rw [← Tensor.Lemmas.matrixEquiv_mul, Lemmas.toDense_matMul]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[(i, j)] * x[j]`. -/
theorem Lemmas.getElem_matVecMul_eq_sum (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[(i, j)] * x[j] := by
  rw [← Lemmas.toDense_matVecMul, Tensor.Lemmas.getElem_matVecMul]
  simp only [Lemmas.getElem_toDense]

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[(i, j)]`. -/
theorem Lemmas.getElem_vecMatMul_eq_sum (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[(i, j)] := by
  rw [← Lemmas.vecMatMul_toDense, Tensor.Lemmas.getElem_vecMatMul]
  simp only [Lemmas.getElem_toDense]

/-- The matrix of the transpose of `A` is the transpose of the matrix of `A`. -/
theorem Lemmas.matrixEquiv_transpose (A : CscMatrix R I J) :
    Tensor.matrixEquiv (CsrMatrix.toDense A.transpose) =
      (Tensor.matrixEquiv (toDense A)).transpose := by
  rw [Lemmas.toDense_transpose, Tensor.Lemmas.matrixEquiv_transpose]


/-- `A.diagonal` is `Matrix.diag` of the matrix of `A`. -/
theorem Lemmas.linearEquivFun_diagonal (A : CscMatrix R I I) :
    Tensor.linearEquivFun A.diagonal = Matrix.diag (Tensor.matrixEquiv (toDense A)) := by
  funext i
  simp [Lemmas.getElem_diagonal]

/-- `A.IsSymmetric` is `Matrix.IsSymm` of the matrix of `A`. -/
theorem Lemmas.isSymmetric_iff_isSymm (A : CscMatrix R I I) :
    A.IsSymmetric ↔ (Tensor.matrixEquiv (toDense A)).IsSymm := by
  rw [Lemmas.isSymmetric_iff_toDense, Matrix.IsSymm, ← Lemmas.matrixEquiv_transpose,
    (Tensor.matrixEquiv (X := R)).injective.eq_iff]

/-- The matrix of `A.submatrix rows cols` is `Matrix.submatrix` of the matrix of `A` along the order
embeddings of the selections. -/
theorem Lemmas.matrixEquiv_submatrix (A : CscMatrix R I J) (rows : SparseVector.Pattern nI)
    (cols : SparseVector.Pattern nJ) :
    Tensor.matrixEquiv (toDense (A.submatrix rows cols)) =
      (Tensor.matrixEquiv (toDense A)).submatrix (fun i => (fromFin (rows.orderEmbedding i) : I))
        (fun j => (fromFin (cols.orderEmbedding j) : J)) := by
  ext i j
  rw [Lemmas.matrixEquiv_toDense_apply, Matrix.submatrix_apply, Lemmas.matrixEquiv_toDense_apply, Lemmas.getElem_submatrix]
  rfl

/-- The product `A *ᵥ ·` as an `R`-linear map. -/
def matVecMulLinearMap (A : CscMatrix R I J) : Tensor R J →ₗ[R] Tensor R I where
  toFun x := A *ᵥ x
  map_add' x y := Tensor.linearEquivFun.injective (by
    simp only [Lemmas.matrixEquiv_mulVec, map_add, Matrix.mulVec_add])
  map_smul' c x := Tensor.linearEquivFun.injective (by
    simp only [Lemmas.matrixEquiv_mulVec, map_smul, Matrix.mulVec_smul, RingHom.id_apply])

@[simp] theorem Lemmas.coe_matVecMulLinearMap (A : CscMatrix R I J) :
    ⇑A.matVecMulLinearMap = (A *ᵥ ·) := rfl

end CscMatrix

end NumLean
