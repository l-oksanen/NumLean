module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.Internal.SparseMatrixDiagonal.Dispatch

/-!
# The diagonal of a square sparse matrix

For a square `CsrMatrix X I I` or `CscMatrix X I I`, `A.diagonal : Tensor X I` is the dense vector of the entries
`A[i, i]` (`Lemmas.getElem_diagonal`; also the diagonal of `toDense A`, `Lemmas.getElem_diagonal_eq_toDense`). An
index with no stored entry on the diagonal has the diagonal entry `0`, so the entry type needs only `Zero`. The
laws hold exactly for every entry type with a flat representation: the values are moved, not computed.

Compiled code runs `diagonalImpl` (`@[csimp]`, `Lemmas.diagonal_eq_diagonalImpl`): one bisection per row (per column
for `CscMatrix`), `O(n log(row length))` for an `n × n` matrix, described in
`Internal/SparseMatrixDiagonal/Dispatch.lean`. The laws are in `Sparse/SparseMatrixDiagonalLemmas.lean`.
-/

@[expose] public section

namespace NumLean

universe u v

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

namespace CsrMatrix

/-- The diagonal of `A`: entry `i` is `A[i, i]` (`Lemmas.getElem_diagonal`), `0` if the diagonal entry is not
stored. Compiled code runs `diagonalImpl`, one search per row, `O(nI * log(row length))`. -/
def diagonal (A : CsrMatrix X I I) : Tensor X I := Tensor.ofFn fun i => A[i, i]

/-- The run-time body of `diagonal` (`Lemmas.diagonal_eq_diagonalImpl`): the diagonal kernel on the layout, read
as a `Tensor X I` (no copy). -/
@[inline] def diagonalImpl (A : CsrMatrix X I I) : Tensor X I :=
  (CompressedLayout.Internal.diagonal A.layout).reindex rfl

/-! ### Proof obligations

The kernel computes the entries `A[i, i]`. -/

/-- Compiled code runs `diagonal` as `diagonalImpl`. -/
@[csimp] theorem Lemmas.diagonal_eq_diagonalImpl : @diagonal = @diagonalImpl := by
  funext X I Ks K nX nI _ _ _ _ _ A
  refine Tensor.Lemmas.ext fun i => ?_
  rw [diagonal, diagonalImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_diagonal]
  rfl

attribute [irreducible] diagonal

end CsrMatrix

namespace CscMatrix

/-- The diagonal of `A`: entry `i` is `A[i, i]` (`Lemmas.getElem_diagonal`), `0` if the diagonal entry is not
stored. Compiled code runs `diagonalImpl`, one search per column, `O(nI * log(column length))`. -/
def diagonal (A : CscMatrix X I I) : Tensor X I := Tensor.ofFn fun i => A[i, i]

/-- The run-time body of `diagonal` (`Lemmas.diagonal_eq_diagonalImpl`): the diagonal kernel on the layout (a
segment is a column), read as a `Tensor X I` (no copy). -/
@[inline] def diagonalImpl (A : CscMatrix X I I) : Tensor X I :=
  (CompressedLayout.Internal.diagonal A.layout).reindex rfl

/-! ### Proof obligations

The kernel computes the entries `A[i, i]`. -/

/-- Compiled code runs `diagonal` as `diagonalImpl`. -/
@[csimp] theorem Lemmas.diagonal_eq_diagonalImpl : @diagonal = @diagonalImpl := by
  funext X I Ks K nX nI _ _ _ _ _ A
  refine Tensor.Lemmas.ext fun i => ?_
  rw [diagonal, diagonalImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_diagonal]
  rfl

attribute [irreducible] diagonal

end CscMatrix

end NumLean
