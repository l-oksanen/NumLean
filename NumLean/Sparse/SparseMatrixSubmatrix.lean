module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.CsrCscConversion
public import NumLean.Sparse.SparseVector.PatternLemmas
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Formula
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Dispatch

/-!
# The submatrix of a sparse matrix by selections of rows and columns

For a `CsrMatrix X I J` or a `CscMatrix X I J` and selections `rows` of the rows and `cols` of the columns,
`A.submatrix rows cols` is the matrix of the rows `rows[i]` and the columns `cols[j]` of `A`, with rows of type
`Fin rows.nnz` and columns of type `Fin cols.nnz`: `(A.submatrix rows cols)[i, j] = A[fromFin rows[i], fromFin cols[j]]`
(`Lemmas.getElem_submatrix`, and for the dense matrix `Lemmas.getElem_toDense_submatrix`), with no hypothesis and
exactly for every entry type: the values are moved, not computed.

A selection is a `SparseVector.Pattern`, the selected positions strictly increasing and bounded, so the submatrix
keeps the rows and the columns in their order and without repetition, which is what the elimination of the Dirichlet
conditions of a finite element system needs (`A.submatrix free free`, `A.submatrix free fixed`). The checked form
`A.submatrix? rows cols` takes `IndexArray`s and gives `none` unless they are patterns (`Lemmas.submatrix?_eq_some`).
`CscMatrix.submatrix` is `CsrMatrix.submatrix` through `transpose`, which moves no data (`Lemmas.transpose_submatrix`).

The definitions are the formula (the stored entries of the selected rows, by one search per selected position), and
compiled code runs `submatrixImpl` (`@[csimp]`), the kernel of `Internal/SparseMatrixSubmatrix/`, described in
`Dispatch.lean`. The laws are in `Sparse/SparseMatrixSubmatrixLemmas.lean`.
-/

@[expose] public section

namespace NumLean

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ]
  [Zero X]

namespace CsrMatrix

variable (A : CsrMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The rows `rows[i]` and the columns `cols[j]` of `A` (`Lemmas.getElem_submatrix`), in their order. The formula:
the linear positions `r` of `Fin (rows.nnz * cols.nnz)` whose entry `A.pattern.find rows[r.divNat] cols[r.modNat]`
is stored (`SparseVector.Pattern.filter`), as the linear pattern of the result (`CompressedLayout.ofLinear`), with
the values `A.layout.get rows[r.divNat] cols[r.modNat]`, moved and never added. Compiled code runs `submatrixImpl`,
`O(nJ + rows.nnz + stored entries of the selected rows)`. -/
def submatrix : CsrMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  let kept := SparseVector.Pattern.filter (rows.nnz * cols.nnz) fun r =>
    (A.pattern.find rows[r.divNat] (cols[r.modNat]).1).isSome
  ⟨CompressedLayout.ofLinear kept (Tensor.ofFn fun j =>
    let r := kept[j]
    A.layout.get rows[r.divNat] cols[r.modNat])⟩

/-- The run-time body of `submatrix` (`Lemmas.submatrix_eq_submatrixImpl`): the submatrix kernel on the layout, the
segments being the rows. -/
@[inline] def submatrixImpl : CsrMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  ⟨CompressedLayout.Internal.submatrix A.layout rows cols⟩

/-- The submatrix of the arrays `rows` and `cols` if they are patterns, `none` otherwise: the test of
`SparseVector.Pattern.mk?` (sorted and bounded), on both (`Lemmas.submatrix?_eq_some`). -/
def submatrix? {k l : Nat} (rows : IndexArray k) (cols : IndexArray l) :
    Option (CsrMatrix X (Fin k) (Fin l)) :=
  match SparseVector.Pattern.mk? (n := nI) rows, SparseVector.Pattern.mk? (n := nJ) cols with
  | some r, some c =>
    if hr : r.nnz = k then if hc : c.nnz = l then some (hr ▸ hc ▸ A.submatrix r c) else none else none
  | _, _ => none

end CsrMatrix

namespace CscMatrix

variable (A : CscMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The rows `rows[i]` and the columns `cols[j]` of `A` (`Lemmas.getElem_submatrix`), in their order. The formula,
as for `CsrMatrix.submatrix` with the segments being the columns: the linear positions `r` of
`Fin (cols.nnz * rows.nnz)` whose entry `A.pattern.find cols[r.divNat] rows[r.modNat]` is stored, as the linear
pattern of the result, with the values `A.layout.get cols[r.divNat] rows[r.modNat]`. Compiled code runs
`submatrixImpl`, `O(nI + cols.nnz + stored entries of the selected columns)`. -/
def submatrix : CscMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  let kept := SparseVector.Pattern.filter (cols.nnz * rows.nnz) fun r =>
    (A.pattern.find cols[r.divNat] (rows[r.modNat]).1).isSome
  ⟨CompressedLayout.ofLinear kept (Tensor.ofFn fun j =>
    let r := kept[j]
    A.layout.get cols[r.divNat] rows[r.modNat])⟩

/-- The run-time body of `submatrix` (`Lemmas.submatrix_eq_submatrixImpl`): the submatrix kernel on the layout, the
segments being the columns. -/
@[inline] def submatrixImpl : CscMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  ⟨CompressedLayout.Internal.submatrix A.layout cols rows⟩

/-- The submatrix of the arrays `rows` and `cols` if they are patterns, `none` otherwise: the test of
`SparseVector.Pattern.mk?` (sorted and bounded), on both (`Lemmas.submatrix?_eq_some`). -/
def submatrix? {k l : Nat} (rows : IndexArray k) (cols : IndexArray l) :
    Option (CscMatrix X (Fin k) (Fin l)) :=
  match SparseVector.Pattern.mk? (n := nI) rows, SparseVector.Pattern.mk? (n := nJ) cols with
  | some r, some c =>
    if hr : r.nnz = k then if hc : c.nnz = l then some (hr ▸ hc ▸ A.submatrix r c) else none else none
  | _, _ => none

end CscMatrix

/-! ### Proof obligations

The kernel computes the formula. -/

namespace CsrMatrix

/-- Compiled code runs `submatrix` as `submatrixImpl`. -/
@[csimp] theorem Lemmas.submatrix_eq_submatrixImpl : @submatrix = @submatrixImpl := by
  funext X I J Ks K nX nI nJ _ _ _ _ _ _ A rows cols
  unfold submatrix submatrixImpl
  rw [CompressedLayout.Internal.submatrix_eq, CompressedLayout.Internal.submatrixFormula_eq]

end CsrMatrix

namespace CscMatrix

/-- Compiled code runs `submatrix` as `submatrixImpl`. -/
@[csimp] theorem Lemmas.submatrix_eq_submatrixImpl : @submatrix = @submatrixImpl := by
  funext X I J Ks K nX nI nJ _ _ _ _ _ _ A rows cols
  unfold submatrix submatrixImpl
  rw [CompressedLayout.Internal.submatrix_eq, CompressedLayout.Internal.submatrixFormula_eq]

end CscMatrix

end NumLean
