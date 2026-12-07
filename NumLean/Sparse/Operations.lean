/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.SparseMatrix
public import NumLean.Sparse.SparseMatrixLemmas
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.SparseVector.PatternLemmas
public import NumLean.Sparse.Internal.Compressed.Dispatch
public import NumLean.Sparse.Internal.Diagonal.Dispatch
public import NumLean.Sparse.Internal.Submatrix.Formula
public import NumLean.Sparse.Internal.Submatrix.Dispatch
public import NumLean.Sparse.Internal.Symmetry.Dispatch
public import NumLean.Sparse.Internal.Symmetry.FoldLaws

/-!
# Operations on sparse matrices

Operations on `SparseMatrix o X I J`, by rows (`CsrMatrix`) or by columns (`CscMatrix`), each defined once, in four
sections:

* **Conversions between the orientations.** `A.transpose : SparseMatrix o.flip X J I` is the same layout read the
  other way, no data moves; `toCsr` and `toCsc` are the identity in their own orientation and the real conversion
  otherwise (`CompressedLayout.compressByInner`, at run time a counting sort by the other index).
* **The diagonal.** `A.diagonal : Tensor X I` of a square matrix, and `diagonalImpl`, one bisection per segment (row
  or column).
* **Submatrices.** `A.submatrix rows cols` by two selections (`SparseVector.Pattern`), its run-time body
  `submatrixImpl`, and the checked form `submatrix?` of `IndexArray`s.
* **Symmetry.** `IsSymmetric`, the check `isSymmetric` with its `Decidable` instance, the distance
  `symmetryDefect` from a symmetric matrix, and the run-time bodies `isSymmetricImpl` and `symmetryDefectImpl`.

A square matrix reads its layout as a `CompressedLayout X nI nI` through `Internal.squareLayout` (the outer and the
inner dimension are `nI` at each orientation, but only case by case), so that the diagonal and the mirrored fold
call their layout kernels once.

The theorems are in `Sparse/OperationsLemmas.lean`, in `SparseMatrix.Lemmas`. The proof obligations kept here are
the `@[csimp]` lemmas `Lemmas.diagonal_eq_diagonalImpl`, `Lemmas.submatrix_eq_submatrixImpl`,
`Lemmas.isSymmetric_eq_isSymmetricImpl` and `Lemmas.symmetryDefect_eq_symmetryDefectImpl`, in the
`Proof obligations` blocks after their definitions.
-/

@[expose] public section

namespace NumLean

namespace SparseMatrix

universe u v w

/-! ## Conversions between the orientations

`transpose` reinterprets the layout (`Lemmas.getElem_transpose`, `Lemmas.getElem_transpose_transpose`); `toCsr` and `toCsc`
move the entries when the orientation changes (`Lemmas.toDense_toCsc`, `Lemmas.toDense_toCsr`).
-/

section Convert

variable {o : Orientation} {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

/-- The transpose of `A`: the same layout read in the other orientation (a matrix by rows becomes a matrix by
columns of the transpose, and back), no data moved. It matches on `o` because `o.flip.outer nJ nI = o.outer nI nJ`
holds only case by case. -/
@[inline] def transpose (A : SparseMatrix o X I J) : SparseMatrix o.flip X J I :=
  match o, A with
  | .rows, A => ⟨A.layout⟩
  | .cols, A => ⟨A.layout⟩

/-- The same matrix by rows: `A` itself by rows; by columns the entries compressed by the row index, a real
conversion that moves every entry (`CompressedLayout.compressByInner`; at run time a counting sort by the other
index); `transpose` is the free reinterpretation (`Lemmas.toDense_toCsr`). -/
@[inline] def toCsr [Zero X] (A : SparseMatrix o X I J) : CsrMatrix X I J :=
  match o, A with
  | .rows, A => A
  | .cols, A => ⟨A.layout.compressByInner⟩

/-- The same matrix by columns: `A` itself by columns; by rows the entries compressed by the column index, a real
conversion that moves every entry (`CompressedLayout.compressByInner`; at run time a counting sort by the other
index); `transpose` is the free reinterpretation (`Lemmas.toDense_toCsc`). -/
@[inline] def toCsc [Zero X] (A : SparseMatrix o X I J) : CscMatrix X I J :=
  match o, A with
  | .rows, A => ⟨A.layout.compressByInner⟩
  | .cols, A => A

end Convert

/-! ## The diagonal

For a square matrix, `A.diagonal : Tensor X I` is the dense vector of the entries `A[i, i]`
(`Lemmas.getElem_diagonal`); an index with no stored diagonal entry has the entry `0`, so the entry type needs only
`Zero`. Compiled code runs `diagonalImpl` (`@[csimp]`), one bisection per segment, `O(n log(segment length))`,
described in `Internal/Diagonal/Dispatch.lean`.
-/

section Diagonal

variable {o : Orientation} {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- The layout of a square matrix as a `CompressedLayout X nI nI`: `A.layout` itself, whose outer and inner
dimension `o.outer nI nI` and `o.inner nI nI` are `nI` case by case. The layout kernels of a square matrix (the
diagonal, the mirrored fold) are called on it. -/
@[inline] def Internal.squareLayout (A : SparseMatrix o X I I) : CompressedLayout X nI nI :=
  match o, A with
  | .rows, A => A.layout
  | .cols, A => A.layout

variable [Zero X]

/-- The diagonal of `A`: entry `i` is `A[i, i]` (`Lemmas.getElem_diagonal`), `0` if the diagonal entry is not
stored. Compiled code runs `diagonalImpl`, one search per segment, `O(nI * log(segment length))`. -/
def diagonal (A : SparseMatrix o X I I) : Tensor X I := Tensor.ofFn fun i => A[i, i]

/-- The run-time body of `diagonal` (`Lemmas.diagonal_eq_diagonalImpl`): the diagonal kernel on the square layout,
read as a `Tensor X I` (no copy). -/
@[inline] def diagonalImpl (A : SparseMatrix o X I I) : Tensor X I :=
  (CompressedLayout.Internal.diagonal (Internal.squareLayout A)).reindex rfl

/-! ### Proof obligations

The kernel computes the entries `A[i, i]`. -/

/-- Compiled code runs `diagonal` as `diagonalImpl`. -/
@[csimp] theorem Lemmas.diagonal_eq_diagonalImpl : @diagonal = @diagonalImpl := by
  funext o X I Ks K nX nI _ _ _ _ _ A
  refine Tensor.Lemmas.ext fun i => ?_
  rw [diagonal, diagonalImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_diagonal]
  cases o <;> rfl

attribute [irreducible] diagonal

end Diagonal

/-! ## Submatrices

`A.submatrix rows cols` is the matrix of the rows `rows[i]` and the columns `cols[j]` of `A`, for selections that
are `SparseVector.Pattern`s, so rows and columns keep their order and are not repeated; the values are moved, not
computed (`Lemmas.getElem_submatrix`). The checked form `A.submatrix? rows cols` takes `IndexArray`s and gives
`none` unless they are patterns. The definition is the formula; compiled code runs `submatrixImpl` (`@[csimp]`), the
kernel of `Internal/Submatrix/`, described in `Dispatch.lean`. Both pass the selections to the layout in the order
of its segments: the rows then the columns by rows, the columns then the rows by columns.
-/

section Submatrix

variable {o : Orientation} {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ]
  [Zero X]

/-- The rows `rows[i]` and the columns `cols[j]` of `A` (`Lemmas.getElem_submatrix`), in their order. The formula
(`CompressedLayout.Internal.submatrixFormula` of the layout, the selection of the segments first; in public names
`CompressedLayout.Internal.submatrixFormula_eq`): the linear positions `r` of `Fin (outerSel.nnz * innerSel.nnz)`
whose entry `A.pattern.find outerSel[r.divNat] innerSel[r.modNat]` is stored (`SparseVector.Pattern.filter`), as the
linear pattern of the result (`CompressedLayout.ofLinear`), with the values
`A.layout.get outerSel[r.divNat] innerSel[r.modNat]`, moved and never added; `outerSel` is `rows` by rows and `cols`
by columns. Compiled code runs `submatrixImpl`, `O(nJ + rows.nnz + stored entries of the selected rows)` by rows
(rows and columns exchanged by columns). -/
def submatrix (A : SparseMatrix o X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ) :
    SparseMatrix o X (Fin rows.nnz) (Fin cols.nnz) :=
  match o, A with
  | .rows, A => ⟨CompressedLayout.Internal.submatrixFormula A.layout rows cols⟩
  | .cols, A => ⟨CompressedLayout.Internal.submatrixFormula A.layout cols rows⟩

/-- The run-time body of `submatrix` (`Lemmas.submatrix_eq_submatrixImpl`): the submatrix kernel on the layout, with
the selections in the order of its segments. -/
@[inline] def submatrixImpl (A : SparseMatrix o X I J) (rows : SparseVector.Pattern nI)
    (cols : SparseVector.Pattern nJ) : SparseMatrix o X (Fin rows.nnz) (Fin cols.nnz) :=
  match o, A with
  | .rows, A => ⟨CompressedLayout.Internal.submatrix A.layout rows cols⟩
  | .cols, A => ⟨CompressedLayout.Internal.submatrix A.layout cols rows⟩

/-- The submatrix of the arrays `rows` and `cols` if they are patterns, `none` otherwise: the test of
`SparseVector.Pattern.mk?` (sorted and bounded), on both (`Lemmas.submatrix?_eq_some`). -/
def submatrix? (A : SparseMatrix o X I J) {k l : Nat} (rows : IndexArray k) (cols : IndexArray l) :
    Option (SparseMatrix o X (Fin k) (Fin l)) :=
  match SparseVector.Pattern.mk? (n := nI) rows, SparseVector.Pattern.mk? (n := nJ) cols with
  | some r, some c =>
    if hr : r.nnz = k then if hc : c.nnz = l then some (hr ▸ hc ▸ A.submatrix r c) else none else none
  | _, _ => none

/-! ### Proof obligations

The kernel computes the formula. -/

/-- Compiled code runs `submatrix` as `submatrixImpl`. -/
@[csimp] theorem Lemmas.submatrix_eq_submatrixImpl : @submatrix = @submatrixImpl := by
  funext o X I J Ks K nX nI nJ _ _ _ _ _ _ A rows cols
  cases o <;> simp only [submatrix, submatrixImpl, CompressedLayout.Internal.submatrix_eq]

end Submatrix

/-! ## Symmetry

For a square matrix with scalar entries `R`: `A.IsSymmetric` is `∀ i j, A[i, j] = A[j, i]`, decided by the check
`A.isSymmetric : Bool` (`Lemmas.isSymmetric_eq_true_iff`, for a lawful `==`); `A.symmetryDefect : R` is the distance
from a symmetric matrix, the sup norm of `A[i, j] - A[j, i]` at exact real scalars
(`Lemmas.symmetryDefect_eq_norm`). Both are folds over the stored entries (`foldStored`), each compared with its
mirror; compiled code runs `isSymmetricImpl` and `symmetryDefectImpl` (`@[csimp]`), the mirrored fold
`CompressedLayout.Internal.mirrorFold` of the square layout.
-/

section Symmetry

variable {o : Orientation} {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat}
  [IndexType I nI]

section Check

variable [Zero R]

/-- `A` is symmetric: the entry `(i, j)` is the entry `(j, i)`, for every `i` and `j` (not stored entries are `0`). -/
def IsSymmetric (A : SparseMatrix o R I I) : Prop := ∀ i j : I, A[i, j] = A[j, i]

/-- The check that `A` is symmetric: every stored value `v` at the row `i` and the column `j` equals the entry
`A[j, i]` across the diagonal, with `==`. For a lawful `==` it is `true` iff `A.IsSymmetric`
(`Lemmas.isSymmetric_eq_true_iff`); at floats it is this fold. Compiled code runs `isSymmetricImpl`, one search per
stored entry. -/
def isSymmetric [BEq R] (A : SparseMatrix o R I I) : Bool :=
  A.foldStored true fun acc i j v => acc && v == A[j, i]

/-- The run-time body of `isSymmetric` (`Lemmas.isSymmetric_eq_isSymmetricImpl`): `mirrorFold` of the square
layout. -/
@[inline] def isSymmetricImpl [BEq R] (A : SparseMatrix o R I I) : Bool :=
  CompressedLayout.Internal.mirrorFold (Internal.squareLayout A) true fun acc v w => acc && v == w

/-! ### Proof obligations

The kernel computes the fold. -/

/-- Compiled code runs `isSymmetric` as `isSymmetricImpl`. -/
@[csimp] theorem Lemmas.isSymmetric_eq_isSymmetricImpl : @isSymmetric = @isSymmetricImpl := by
  funext o R Rs _ _ I nI _ _ _ A
  unfold isSymmetric isSymmetricImpl foldStored
  rw [CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  cases o <;> simp only [Internal.squareLayout, Lemmas.getElem_eq_get, get, IndexType.toFin_fromFin]

/-- Symmetry is decided by the check `isSymmetric` (`Lemmas.isSymmetric_eq_true_iff`). -/
instance [BEq R] [LawfulBEq R] (A : SparseMatrix o R I I) : Decidable A.IsSymmetric :=
  decidable_of_iff (A.isSymmetric = true) (Internal.foldStored_mirror_iff A)

attribute [irreducible] isSymmetric

end Check

section Defect

variable [ROps R]

/-- The largest `|v - A[j, i]|` over the stored values `v` at the entries `(i, j)`, from `0`. At exact real scalars
it is the sup norm of `A[i, j] - A[j, i]` over all pairs (`Lemmas.symmetryDefect_eq_norm`); at floats it is this
fold. Compiled code runs `symmetryDefectImpl`, one search per stored entry. -/
def symmetryDefect (A : SparseMatrix o R I I) : R :=
  A.foldStored 0 fun acc i j v => ROps.max acc (ROps.abs (v - A[j, i]))

/-- The run-time body of `symmetryDefect` (`Lemmas.symmetryDefect_eq_symmetryDefectImpl`): `mirrorFold` of the
square layout. -/
@[inline] def symmetryDefectImpl (A : SparseMatrix o R I I) : R :=
  CompressedLayout.Internal.mirrorFold (Internal.squareLayout A) 0 fun acc v w => ROps.max acc (ROps.abs (v - w))

/-! ### Proof obligations

The kernel computes the fold. -/

/-- Compiled code runs `symmetryDefect` as `symmetryDefectImpl`. -/
@[csimp] theorem Lemmas.symmetryDefect_eq_symmetryDefectImpl :
    @symmetryDefect = @symmetryDefectImpl := by
  funext o R Rs _ _ I nI _ _ A
  unfold symmetryDefect symmetryDefectImpl foldStored
  rw [CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  cases o <;> simp only [Internal.squareLayout, Lemmas.getElem_eq_get, get, IndexType.toFin_fromFin]

attribute [irreducible] symmetryDefect

end Defect

end Symmetry

end SparseMatrix

end NumLean
