module

public import NumLean.Sparse.SparseMatrixDiagonal
public import NumLean.Sparse.CscMatrixLemmas

/-!
# The diagonal of a square sparse matrix: lemmas

The laws of `Sparse/SparseMatrixDiagonal.lean`, in `CsrMatrix.Lemmas` and `CscMatrix.Lemmas`:
`getElem_diagonal : A.diagonal[i] = A[i, i]`, exact for every entry type `X`, and `getElem_diagonal_eq_toDense`, the
same as the diagonal entry of the dense matrix.
-/

@[expose] public section

namespace NumLean

universe u v

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

namespace CsrMatrix.Lemmas

/-- Entry `i` of the diagonal of `A` is `A[i, i]`. Exact for every `X`. -/
theorem getElem_diagonal (A : CsrMatrix X I I) (i : I) : A.diagonal[i] = A[i, i] := by
  rw [diagonal]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `i` of the diagonal of `A` is the diagonal entry of the dense matrix. -/
theorem getElem_diagonal_eq_toDense (A : CsrMatrix X I I) (i : I) :
    A.diagonal[i] = (toDense A)[i, i] := by
  rw [getElem_diagonal, getElem_toDense]

end CsrMatrix.Lemmas

namespace CscMatrix.Lemmas

/-- Entry `i` of the diagonal of `A` is `A[i, i]`. Exact for every `X`. -/
theorem getElem_diagonal (A : CscMatrix X I I) (i : I) : A.diagonal[i] = A[i, i] := by
  rw [diagonal]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `i` of the diagonal of `A` is the diagonal entry of the dense matrix. -/
theorem getElem_diagonal_eq_toDense (A : CscMatrix X I I) (i : I) :
    A.diagonal[i] = (toDense A)[i, i] := by
  rw [getElem_diagonal, getElem_toDense]

end CscMatrix.Lemmas

end NumLean
