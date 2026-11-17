module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.CsrCscConversion
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Dispatch

/-!
# The submatrix of a sparse matrix by selections of rows and columns

For a `CsrMatrix X I J` or a `CscMatrix X I J` and selections `rows` of the rows and `cols` of the columns,
`A.submatrix rows cols` is the matrix of the rows `rows[i]` and the columns `cols[j]` of `A`, with rows of type
`Fin rows.nnz` and columns of type `Fin cols.nnz`:

```lean
(A.submatrix rows cols)[(i, j)] = A[(fromFin rows[i], fromFin cols[j])]             -- `getElem_submatrix`
(toDense (A.submatrix rows cols))[(i, j)] = (toDense A)[(fromFin rows[i], fromFin cols[j])]
```

Here `p[k] : Fin n` is the `k`-th position of a pattern `p` (`SparseVectorPattern.lean`) and `fromFin` turns
it into an index of the index type. The statements have no hypothesis.

## The selections

A selection is a `SparseVector.Pattern`: the selected positions, strictly increasing and bounded. So the
submatrix keeps the rows and the columns in their order and without repetition, which is what the elimination
of the Dirichlet conditions of a finite element system needs (`A.submatrix free free` and
`A.submatrix free fixed`). A selection that repeats or permutes positions is a reordering of the matrix, out of
the scope of this operation.

## What it costs

One pass over the columns builds the rank table of `cols` (the partial inverse of the column selection: a
column of `A` to its position in the submatrix, if any); one pass over the stored entries of the selected rows
counts the kept entries per row, the prefix sum of the counts gives the pointers, and a second pass writes the
new column indices and the source positions of the kept entries, through which the values are gathered:
`O(nJ + rows.nnz + stored entries of the selected rows)` for a `CsrMatrix` (rows and columns exchanged for a
`CscMatrix`).

## Exactness

The values are moved, not computed: the laws hold for every entry type `X` with a flat representation
(floats, small tensors, …), exactly, with no condition on `X` and no rounding. A stored `-0.0` stays `-0.0`;
an entry that is not stored is `0`.

`CscMatrix.submatrix` is `CsrMatrix.submatrix` through `transpose`, which moves no data
(`transpose_submatrix`): the kernel runs on the segments of the layout, rows or columns.

The kernels, their specifications and the dispatch over the index widths (chosen once per call, with a cold
formula where a size does not fit a machine word) are in `Internal/SparseMatrixSubmatrix/`.
-/

@[expose] public section

namespace NumLean

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ]
  [Zero X]

namespace CsrMatrix

variable (A : CsrMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The rows `rows[i]` and the columns `cols[j]` of `A` (`getElem_submatrix`), in their order. The selections
are sorted patterns without repetition. One pass over the stored entries of the selected rows
(`Internal.submatrix`); `O(nJ + rows.nnz + stored entries of the selected rows)`. -/
@[inline] def submatrix : CsrMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  Internal.submatrix A rows cols

/-- The entry `(i, j)` of the submatrix is the entry `(rows[i], cols[j])` of `A`. Exact for every `X`. -/
theorem getElem_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (A.submatrix rows cols)[(i, j)] = A[((fromFin rows[i] : I), (fromFin cols[j] : J))] :=
  Internal.getElem_submatrix A rows cols i j

/-- The dense submatrix has the entries `(rows[i], cols[j])` of the dense matrix. -/
theorem getElem_toDense_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (toDense (A.submatrix rows cols))[(i, j)] = (toDense A)[((fromFin rows[i] : I), (fromFin cols[j] : J))] := by
  rw [getElem_toDense, getElem_toDense, getElem_submatrix]

end CsrMatrix

namespace CscMatrix

variable (A : CscMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The rows `rows[i]` and the columns `cols[j]` of `A` (`getElem_submatrix`), in their order. The selections
are sorted patterns without repetition. One pass over the stored entries of the selected columns
(`Internal.submatrix`); `O(nI + cols.nnz + stored entries of the selected columns)`. -/
@[inline] def submatrix : CscMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  Internal.submatrix A rows cols

/-- The entry `(i, j)` of the submatrix is the entry `(rows[i], cols[j])` of `A`. Exact for every `X`. -/
theorem getElem_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (A.submatrix rows cols)[(i, j)] = A[((fromFin rows[i] : I), (fromFin cols[j] : J))] :=
  Internal.getElem_submatrix A rows cols i j

/-- The dense submatrix has the entries `(rows[i], cols[j])` of the dense matrix. -/
theorem getElem_toDense_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (toDense (A.submatrix rows cols))[(i, j)] = (toDense A)[((fromFin rows[i] : I), (fromFin cols[j] : J))] := by
  rw [getElem_toDense, getElem_toDense, getElem_submatrix]

end CscMatrix

/-! ## Through transpose -/

namespace CsrMatrix

variable (A : CsrMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The CSC submatrix is the CSR one through `transpose`, which moves no data. -/
theorem transpose_submatrix :
    (A.submatrix rows cols).transpose = A.transpose.submatrix cols rows :=
  Internal.transpose_submatrix A rows cols

end CsrMatrix

namespace CscMatrix

variable (A : CscMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The CSR submatrix is the CSC one through `transpose`, which moves no data. -/
theorem transpose_submatrix :
    (A.submatrix rows cols).transpose = A.transpose.submatrix cols rows :=
  Internal.transpose_submatrix A rows cols

end CscMatrix

-- Last: both `transpose_submatrix` proofs are `Internal.transpose_submatrix`, which needs both `submatrix`
-- definitions reducible.
attribute [irreducible] CsrMatrix.submatrix CscMatrix.submatrix

end NumLean
