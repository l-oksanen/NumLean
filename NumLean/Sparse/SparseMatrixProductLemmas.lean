module

public import NumLean.Sparse.SparseMatrixProduct
public import NumLean.Sparse.CsrMatrixLemmas
public import NumLean.Sparse.CscMatrixLemmas

/-!
# Products of a sparse matrix: lemmas

The laws of `Sparse/SparseMatrixProduct.lean`, for `CsrMatrix` and `CscMatrix` (namespaces `CsrMatrix.Lemmas`
and `CscMatrix.Lemmas`), in this order:

1. The sums, over a commutative ring: `getElem_matVecMul : (A *ᵥ x)[i] = ∑ j, A[i, j] * x[j]`,
   `getElem_vecMatMul : (x *ᵥ A)[j] = ∑ i, x[i] * A[i, j]` and
   `getElem_matMul : (A *ᵥ B)[i, l] = ∑ j, A[i, j] * B[j, l]`. The entries that are not stored contribute `0`.
2. The folds, `getElem_matVecMul_eq_foldSegment`, `getElem_vecMatMul_eq_foldInner`, `getElem_matMul_eq_foldSegment`
   (`CsrMatrix`) and `getElem_matVecMul_eq_foldInner`, `getElem_vecMatMul_eq_foldSegment`,
   `getElem_matMul_eq_foldInner` (`CscMatrix`): the evaluation that fixes the order of the additions, which holds
   for every scalar type, floats included. A fold over one segment adds the stored entries of the row (or column)
   in stored order; a fold over one inner index adds them in increasing stored position, segment by segment.
3. The dense forms: `toDense_matVecMul`, `vecMatMul_toDense`, `toDense_matMul`, the product of `toDense A` is the
   product with `A`.
-/

@[expose] public section

namespace NumLean

universe v w

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {J : Type w} {L : Type}
  {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

namespace CsrMatrix.Lemmas

/-! ### The sums -/

section Sum

variable [CommRing R]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. The entries that are not stored contribute `0`. -/
theorem getElem_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => x[j])]
  rfl

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. The entries that are not stored contribute `0`. -/
theorem getElem_vecMatMul (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun i => x[i])]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. The entries that are not stored contribute `0`. -/
theorem getElem_matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun j => B[(j, l)])]
  rfl

end Sum

/-! ### The folds, for every scalar type -/

section Fold

variable [Zero R] [Add R] [Mul R]

/-- Entry `i` of `A *ᵥ x` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * x[j]` in stored order from `0`. It holds for every `R`, floats included, where `getElem_matVecMul` needs a commutative ring. -/
theorem getElem_matVecMul_eq_foldSegment (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `j` of `x *ᵥ A` as the evaluation that the compiled code runs: the fold over the column `j`, adding
`v * x[i]` in increasing stored position (row by row) from `0`. It holds for every `R`, floats included, where `getElem_vecMatMul` needs a commutative ring. -/
theorem getElem_vecMatMul_eq_foldInner (x : Tensor R I) (A : CsrMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul]
  exact Tensor.Lemmas.getElem_ofFn _ j

/-- Entry `(i, l)` of `A *ᵥ B` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * B[j, l]` in stored order from `0`. It holds for every `R`, floats included, where `getElem_matMul` needs a commutative ring. -/
theorem getElem_matMul_eq_foldSegment (A : CsrMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul]
  exact Tensor.Lemmas.getElem_ofFn _ (i, l)

end Fold

/-! ### The dense products -/

section Dense

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem toDense_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.Lemmas.ext fun i => by
    rw [Tensor.Lemmas.getElem_matVecMul, getElem_matVecMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem vecMatMul_toDense (x : Tensor R I) (A : CsrMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.Lemmas.ext fun j => by
    rw [Tensor.Lemmas.getElem_vecMatMul, getElem_vecMatMul]
    exact Finset.sum_congr rfl fun i _ => by rw [getElem_toDense]

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem toDense_matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.Lemmas.ext fun (i, l) => by
    rw [Tensor.Lemmas.getElem_matMul, getElem_matMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

end Dense

end CsrMatrix.Lemmas

namespace CscMatrix.Lemmas

/-! ### The sums -/

section Sum

variable [CommRing R]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. The entries that are not stored contribute `0`. -/
theorem getElem_matVecMul (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => x[j])]
  rfl

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. The entries that are not stored contribute `0`. -/
theorem getElem_vecMatMul (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldSegment_mul_eq_sum (y := fun i => x[i])]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. The entries that are not stored contribute `0`. -/
theorem getElem_matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul, Tensor.Lemmas.getElem_ofFn, CompressedLayout.Internal.foldInner_mul_eq_sum (y := fun j => B[(j, l)])]
  rfl

end Sum

/-! ### The folds, for every scalar type -/

section Fold

variable [Zero R] [Add R] [Mul R]

/-- Entry `i` of `A *ᵥ x` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * x[j]` in increasing stored position (column by column) from `0`. It holds for every `R`, floats included, where `getElem_matVecMul` needs a commutative ring. -/
theorem getElem_matVecMul_eq_foldInner (A : CscMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] := by
  show (matVecMul A x)[i] = _
  rw [matVecMul]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `j` of `x *ᵥ A` as the evaluation that the compiled code runs: the fold over the column `j`, adding
`v * x[i]` in stored order from `0`. It holds for every `R`, floats included, where `getElem_vecMatMul` needs a commutative ring. -/
theorem getElem_vecMatMul_eq_foldSegment (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] := by
  show (vecMatMul x A)[j] = _
  rw [vecMatMul]
  exact Tensor.Lemmas.getElem_ofFn _ j

/-- Entry `(i, l)` of `A *ᵥ B` as the evaluation that the compiled code runs: the fold over the row `i`, adding
`v * B[j, l]` in increasing stored position (column by column) from `0`. It holds for every `R`, floats included, where `getElem_matMul` needs a commutative ring. -/
theorem getElem_matMul_eq_foldInner (A : CscMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] := by
  show (matMul A B)[(i, l)] = _
  rw [matMul]
  exact Tensor.Lemmas.getElem_ofFn _ (i, l)

end Fold

/-! ### The dense products -/

section Dense

variable [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- The dense product of `toDense A` with `x` is the product with `A`. -/
theorem toDense_matVecMul (A : CscMatrix R I J) (x : Tensor R J) : toDense A *ᵥ x = A *ᵥ x :=
  Tensor.Lemmas.ext fun i => by
    rw [Tensor.Lemmas.getElem_matVecMul, getElem_matVecMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

/-- The dense product of `x` with `toDense A` is the product with `A`. -/
theorem vecMatMul_toDense (x : Tensor R I) (A : CscMatrix R I J) : x *ᵥ toDense A = x *ᵥ A :=
  Tensor.Lemmas.ext fun j => by
    rw [Tensor.Lemmas.getElem_vecMatMul, getElem_vecMatMul]
    exact Finset.sum_congr rfl fun i _ => by rw [getElem_toDense]

/-- The dense product of `toDense A` with `B` is the product with `A`. -/
theorem toDense_matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) : toDense A *ᵥ B = A *ᵥ B :=
  Tensor.Lemmas.ext fun (i, l) => by
    rw [Tensor.Lemmas.getElem_matMul, getElem_matMul]
    exact Finset.sum_congr rfl fun j _ => by rw [getElem_toDense]

end Dense

end CscMatrix.Lemmas

end NumLean
