/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Compressed
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.Internal.Compressed.Get
public import NumLean.Sparse.Compressed
public import NumLean.Sparse.SparseVector
public import NumLean.Sparse.CooTensor
public import NumLean.Sparse.Internal.SparseMatrix.Dispatch

/-!
# `SparseMatrix o X I J`: a matrix in compressed sparse layout, by rows or by columns

A matrix with rows of the index type `I` and columns of `J`, stored as in SuiteSparse's CSR (`o = .rows`) or CSC
(`o = .cols`): the `pointers` of the segments (the rows, or the columns), the `indices` of the stored entries in
their segment (the column of a row, the row of a column) and the `values`. It holds a
`CompressedLayout X (o.outer nI nJ) (o.inner nI nJ)` (`Tensor/Compressed.lean`): the CSC matrix is the compressed
layout read by columns. The invariant of its `CompressedPattern` is checked data (`mk?` decides the invariant,
`ofValid` takes the sortedness of checked `Tensor.Offsets` and `Tensor.LookupMap` as a proof). Entries that are not
stored are `0`. The definitions are written once, generic in the orientation `o`; they match on `o` only where the
two readings differ (the read on machine words of `getImpl`, the folds by rows and by columns, the constructions).

* `SparseMatrix.Orientation` (`rows`, `cols`): `o.outer nI nJ` and `o.inner nI nJ` are the outer and the inner
  dimension of the layout, `o.flip` the other orientation; `o.outerIndex`, `o.innerIndex` place an entry `(i, j)`
  in the layout and `o.rowIndex`, `o.colIndex` read it back; `o.outerStride nJ`, `o.innerStride nJ` are the strides
  of the segment and of the inner index in the row-major position of `I × J`.
* `CsrMatrix X I J` and `CscMatrix X I J` are `SparseMatrix .rows X I J` and `SparseMatrix .cols X I J`.
* `pattern`, `values`, `nnz`, `pointers`, `indices` read the layout; `rowOf A k` and `colOf A k` are the row and the
  column of the stored entry `k`, `positions A` the row-major positions of the stored entries in `I × J`.
* `A[i, j]` (`get`) is the stored value found by binary search in the segment of `(i, j)`, `0` otherwise. Compiled
  code reads through `getImpl` (`Lemmas.get_eq_getImpl`, described in `Tensor/Internal/Compressed/Get.lean`).
* `toDense A` is the tensor with the entries `A[i, j]`; compiled code runs one scatter of the values through
  `positions` for both orientations, `O(nI * nJ + nnz)` (`Lemmas.toDense_eq_toDenseImpl`,
  `Internal/SparseMatrix/Dispatch.lean`). `toCoo A` lists the stored entries at `positions`.
* `row A i` of a `CsrMatrix` and `col A j` of a `CscMatrix` copy one segment as a sparse vector; `toSparseVector A`
  reads a `CsrMatrix` as a sparse vector over `I × J`.
* `ofSparseVector`, `ofDense` and `ofCoo` build a matrix of either orientation: by rows the layout of the linear
  pattern, by columns the rows layout compressed by the inner index (a counting sort), and for `ofCoo` the rows
  construction of the swapped entries.
* `foldRow A i`, `foldCol A j` and `foldStored A` fold the stored entries of a row, of a column, and all of them, in
  increasing stored position.
* `0`, `c • A`, `-A` and `addSamePattern A B h` (`h : A.pattern = B.pattern`) act on the values only. There is no
  `Module` instance: `(0 : K) • A` keeps explicit zeros and two matrices are equal only if their patterns are.
* `pointersBuffer`, `indicesBuffer`, `valuesData` and `ofBuffers` hand the arrays to foreign code (SuiteSparse's
  `cs_di`, `cs_dl`) and wrap foreign arrays.

The theorems are in `Sparse/SparseMatrixLemmas.lean`, namespace `SparseMatrix.Lemmas`; only the proof obligations are
here: the `@[csimp]` lemmas `Lemmas.get_eq_getImpl` and `Lemmas.toDense_eq_toDenseImpl`, and `Lemmas.position_lt`,
`Lemmas.position_eq_iff` (the bound of `positions`, and its agreement with the segment and inner index of an entry).
-/

@[expose] public section

namespace NumLean

universe u v w y

/-- The orientation of a compressed sparse matrix: the segments of its layout are its rows (`rows`, CSR) or its
columns (`cols`, CSC). -/
inductive SparseMatrix.Orientation where
  /-- The segments are the rows, the inner indices the columns: SuiteSparse's CSR. -/
  | rows
  /-- The segments are the columns, the inner indices the rows: SuiteSparse's CSC. -/
  | cols
  deriving DecidableEq, Repr

namespace SparseMatrix.Orientation

/-- The outer dimension of the layout of a matrix with `nI` rows and `nJ` columns: the number of its segments,
`nI` by rows and `nJ` by columns. -/
@[reducible, inline] def outer (o : Orientation) (nI nJ : Nat) : Nat :=
  match o with
  | .rows => nI
  | .cols => nJ

/-- The inner dimension of the layout of a matrix with `nI` rows and `nJ` columns: the bound of its indices, `nJ`
by rows and `nI` by columns. -/
@[reducible, inline] def inner (o : Orientation) (nI nJ : Nat) : Nat :=
  match o with
  | .rows => nJ
  | .cols => nI

/-- The other orientation: the orientation of the same layout read as the transpose. -/
@[reducible, inline] def flip (o : Orientation) : Orientation :=
  match o with
  | .rows => .cols
  | .cols => .rows

/-- The stride of the segment in the row-major position `i * nJ + j` of `I × J` (`nJ` columns): `nJ` by rows (the
segment is the row), `1` by columns (the segment is the column). -/
@[reducible, inline] def outerStride (o : Orientation) (nJ : Nat) : Nat :=
  match o with
  | .rows => nJ
  | .cols => 1

/-- The stride of the inner index in the row-major position `i * nJ + j` of `I × J` (`nJ` columns): `1` by rows
(the inner index is the column), `nJ` by columns (the inner index is the row). -/
@[reducible, inline] def innerStride (o : Orientation) (nJ : Nat) : Nat :=
  match o with
  | .rows => 1
  | .cols => nJ

/-- The segment of the entry at the row `i` and the column `j`: `i` by rows, `j` by columns. -/
@[reducible, inline] def outerIndex (o : Orientation) {nI nJ : Nat} (i : Fin nI) (j : Fin nJ) : Fin (o.outer nI nJ) :=
  match o with
  | .rows => i
  | .cols => j

/-- The inner index of the entry at the row `i` and the column `j`: `j` by rows, `i` by columns. -/
@[reducible, inline] def innerIndex (o : Orientation) {nI nJ : Nat} (i : Fin nI) (j : Fin nJ) : Fin (o.inner nI nJ) :=
  match o with
  | .rows => j
  | .cols => i

/-- The row of the entry at the segment `a` and the inner index `b`: `a` by rows, `b` by columns. -/
@[reducible, inline] def rowIndex (o : Orientation) {nI nJ : Nat} (a : Fin (o.outer nI nJ)) (b : Fin (o.inner nI nJ)) :
    Fin nI :=
  match o, a, b with
  | .rows, a, _ => a
  | .cols, _, b => b

/-- The column of the entry at the segment `a` and the inner index `b`: `b` by rows, `a` by columns. -/
@[reducible, inline] def colIndex (o : Orientation) {nI nJ : Nat} (a : Fin (o.outer nI nJ)) (b : Fin (o.inner nI nJ)) :
    Fin nJ :=
  match o, a, b with
  | .rows, _, b => b
  | .cols, a, _ => a

end SparseMatrix.Orientation

/-- A matrix with rows of type `I` and columns of type `J` in compressed sparse layout, by rows (`o = .rows`, CSR) or
by columns (`o = .cols`, CSC): the pointers of the segments, the inner indices and the values. Entries that are not
stored are `0`. -/
structure SparseMatrix (o : SparseMatrix.Orientation) (X : Type u) (I : Type v) (J : Type w)
    {Ks : Type} {K : Type} {nX nI nJ : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ] where
  /-- The pointers of the segments, the inner indices and the values. -/
  layout : CompressedLayout X (o.outer nI nJ) (o.inner nI nJ)

/-- A matrix in compressed sparse row layout, as SuiteSparse's CSR: the row pointers, the column indices and the
values. -/
abbrev CsrMatrix (X : Type u) (I : Type v) (J : Type w)
    {Ks : Type} {K : Type} {nX nI nJ : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ] :=
  SparseMatrix .rows X I J

/-- A matrix in compressed sparse column layout, as SuiteSparse's CSC: the column pointers, the row indices and the
values. -/
abbrev CscMatrix (X : Type u) (I : Type v) (J : Type w)
    {Ks : Type} {K : Type} {nX nI nJ : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ] :=
  SparseMatrix .cols X I J

namespace SparseMatrix

variable {o : Orientation} {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

/-- The pointers and the inner indices of the stored entries. -/
abbrev pattern (A : SparseMatrix o X I J) : CompressedPattern (o.outer nI nJ) (o.inner nI nJ) := A.layout.pattern

/-- The stored values, `values[k]` at the position `k` of the segment that holds `k`. -/
abbrev values (A : SparseMatrix o X I J) : X^[A.pattern.nnz] := A.layout.values

/-- The number of stored entries. -/
abbrev nnz (A : SparseMatrix o X I J) : Nat := A.pattern.nnz

/-- The start of every segment (row or column), and `nnz` at the end. -/
abbrev pointers (A : SparseMatrix o X I J) : Tensor.Offsets (o.outer nI nJ) A.nnz := A.pattern.pointers

/-- The inner index (column of a row, row of a column) of every stored entry. -/
abbrev indices (A : SparseMatrix o X I J) : Tensor.LookupMap A.nnz (o.inner nI nJ) := A.pattern.indices

/-- The row of the stored entry `k`: the segment that holds `k` by rows, its inner index by columns. -/
@[inline] def rowOf (A : SparseMatrix o X I J) (k : Fin A.nnz) : I :=
  fromFin (o.rowIndex (A.pointers.segmentOf k) (A.indices.get k))

/-- The column of the stored entry `k`: its inner index by rows, the segment that holds `k` by columns. -/
@[inline] def colOf (A : SparseMatrix o X I J) (k : Fin A.nnz) : J :=
  fromFin (o.colIndex (A.pointers.segmentOf k) (A.indices.get k))

/-- The matrix with the segment pointers `pointers`, the inner indices `indices` and the values `values`, if they
satisfy the invariant: pointers monotone from `0` to `nnz`, indices below `o.inner nI nJ` and strictly increasing in
every segment. The arguments do not fix `o`: call it with an expected type
(`(SparseMatrix.mk? p i v : Option (CsrMatrix X I J))`) or with `(o := .rows)`. -/
def mk? {k : Nat} (pointers : IndexArray (o.outer nI nJ + 1)) (indices : IndexArray k)
    (values : X^[k]) : Option (SparseMatrix o X I J) :=
  (CompressedLayout.mk? (nInner := o.inner nI nJ) pointers indices values).map (⟨·⟩)

/-- The matrix of checked pointers and indices that are increasing in every segment, given as a proof. -/
def ofValid {k : Nat} (pointers : Tensor.Offsets (o.outer nI nJ) k) (indices : Tensor.LookupMap k (o.inner nI nJ))
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    SparseMatrix o X I J :=
  ⟨⟨⟨k, pointers, indices, h⟩, values⟩⟩

/-! ### Proof obligations

The stored entry `k` is at the row-major position `segmentOf k * o.outerStride nJ + indices[k] * o.innerStride nJ`
of `I × J`: the bound of `positions`, and the agreement of that position with the segment and inner index of an
entry `(i, j)` that `toDenseImpl` needs (`Internal/SparseMatrix/Dispatch.lean`). -/

/-- The row-major position of a stored entry is below `nI * nJ`. -/
theorem Lemmas.position_lt (A : SparseMatrix o X I J) (k : Fin A.nnz) :
    (A.pointers.segmentOf k).1 * o.outerStride nJ + A.indices.table[k] * o.innerStride nJ < nI * nJ := by
  cases o
  · exact Internal.rowsPosition_lt A.pattern k
  · exact Internal.colsPosition_lt A.pattern k

/-- The stored entry `k` is at the row-major position of `ij` exactly when it is in the segment of `ij` at its inner
index. -/
theorem Lemmas.position_eq_iff (A : SparseMatrix o X I J) (ij : I × J) (k : Fin A.nnz) :
    (A.pointers.segmentOf k).1 * o.outerStride nJ + A.indices.table[k] * o.innerStride nJ = (toFin ij).1 ↔
      A.pointers.segmentOf k = o.outerIndex (toFin ij.1) (toFin ij.2) ∧
        A.indices.table[k] = (o.innerIndex (toFin ij.1) (toFin ij.2)).1 := by
  obtain ⟨i, j⟩ := ij
  rw [IndexType.val_toFin_pair]
  cases o
  · exact Internal.rowsPosition_eq_iff A.pattern k (toFin i) (toFin j)
  · exact Internal.colsPosition_eq_iff A.pattern k (toFin i) (toFin j)

/-- The row-major position `toFin (A.rowOf k, A.colOf k)` of every stored entry `k` in `I × J`: `segmentOf k * nJ +
indices[k]` by rows, `segmentOf k + indices[k] * nJ` by columns (`Lemmas.position_lt`). One pass over the segments
(`CompressedPattern.Internal.linearCompiled`, the expansion `Tensor.Offsets.positions` of the pointers), no search;
sorted by rows, distinct but not sorted by columns. -/
@[inline] def positions (A : SparseMatrix o X I J) : Tensor.LookupMap A.nnz (nI * nJ) :=
  ⟨CompressedPattern.Internal.linearCompiled A.pattern (o.outerStride nJ) (o.innerStride nJ) (nI * nJ)
      (Lemmas.position_lt A),
    CompressedPattern.Internal.bounded_linearCompiled A.pattern _ _ _ (Lemmas.position_lt A)⟩

/-- The stored entries as a COO tensor over `I × J`: the entry `k` is `values[k]` at the row-major position
`positions[k]`. The positions are distinct; they are sorted by rows and not by columns. -/
@[inline] def toCoo (A : SparseMatrix o X I J) : CooTensor X (I × J) :=
  ⟨A.nnz, A.positions, A.values⟩

section Get

variable [Zero X]

/-- The entry at `(i, j)`: the stored value if `(i, j)` is stored, found by binary search in its segment (the row
`i` by rows, the column `j` by columns), and `0` otherwise. -/
def get (A : SparseMatrix o X I J) (i : I) (j : J) : X :=
  A.layout.get (o.outerIndex (toFin i) (toFin j)) (o.innerIndex (toFin i) (toFin j))

/-- `A.get i j` with borrowed arguments: the branch of `getImpl` where the size test fails (the body of `get`
written out as more than one call, so that its specialisation stays a call and a caller's loop does not count
references to the matrix). It is specialised for the orientation (`specialize o`), so that the copy of a caller
with a literal orientation takes no orientation argument and does not match on it. -/
@[noinline, specialize o] def Internal.getCold (A : @& SparseMatrix o X I J) (i : @& I) (j : @& J) : X :=
  Tensor.Internal.entry A.values
    (A.pattern.find (o.outerIndex (toFin i) (toFin j)) (o.innerIndex (toFin i) (toFin j)).1)

/-- The run-time body of `get` (`Lemmas.get_eq_getImpl`): the search of the segment and the value read on machine
words (`CompressedLayout.Internal.getUSize`, the outer index first: `i` by rows, `j` by columns), where the sizes fit
a word (`getFit`), and the `Nat` search `Internal.getCold` elsewhere. Described in
`Tensor/Internal/Compressed/Get.lean`. -/
@[inline] def getImpl (A : SparseMatrix o X I J) (i : I) (j : J) : X :=
  if h : CompressedLayout.Internal.getFit A.layout then
    match o, A, h with
    | .rows, A, h =>
      CompressedLayout.Internal.getUSize A.layout (CompressedLayout.Internal.getFit_spec h)
        (IndexType.toUSize i)
        (IndexType.toNat_toUSize_lt i (CompressedLayout.Internal.getFit_spec h).1)
        (IndexType.toUSize j) (IndexType.toNat_toUSize_lt j (CompressedLayout.Internal.getFit_spec h).2.2.2)
    | .cols, A, h =>
      CompressedLayout.Internal.getUSize A.layout (CompressedLayout.Internal.getFit_spec h)
        (IndexType.toUSize j)
        (IndexType.toNat_toUSize_lt j (CompressedLayout.Internal.getFit_spec h).1)
        (IndexType.toUSize i) (IndexType.toNat_toUSize_lt i (CompressedLayout.Internal.getFit_spec h).2.2.2)
  else Internal.getCold A i j

/-! ### Proof obligations

Compiled code reads `A[i, j]` through `getImpl`. -/

/-- Compiled code reads `A[i, j]` through `getImpl`. -/
@[csimp] theorem Lemmas.get_eq_getImpl : @get = @getImpl := by
  funext o X I J Ks K nX nI nJ _ _ _ _ _ _ A i j
  unfold getImpl
  split
  · rename_i h
    have hfit := CompressedLayout.Internal.getFit_spec h
    cases o
    · show A.layout.get (toFin i) (toFin j) = _
      dsimp only
      rw [CompressedLayout.Internal.getUSize_eq]
      congr 1 <;> apply Fin.ext
      · exact (IndexType.toNat_toUSize_of_lt i hfit.1).symm
      · exact (IndexType.toNat_toUSize_of_lt j hfit.2.2.2).symm
    · show A.layout.get (toFin j) (toFin i) = _
      dsimp only
      rw [CompressedLayout.Internal.getUSize_eq]
      congr 1 <;> apply Fin.ext
      · exact (IndexType.toNat_toUSize_of_lt j hfit.1).symm
      · exact (IndexType.toNat_toUSize_of_lt i hfit.2.2.2).symm
  · exact CompressedLayout.Lemmas.get_eq_entry _ _ _

instance : GetElem (SparseMatrix o X I J) (I × J) X (fun _ _ => True) where
  getElem A ij _ := A.get ij.1 ij.2

/-- The dense matrix with the entries `A[i, j]`. Compiled code runs `toDenseImpl` (`Lemmas.toDense_eq_toDenseImpl`):
a scatter of the values into zeros through `positions`, `O(nI * nJ + nnz)` instead of `nI * nJ` searches. -/
def toDense (A : SparseMatrix o X I J) : X^[I, J] :=
  Tensor.ofFn fun ij => A[ij.1, ij.2]

/-- The run-time body of `toDense` (`Lemmas.toDense_eq_toDenseImpl`): the scatter of the values through the row-major
positions of the stored entries, at the strides of the orientation (`SparseMatrix.Internal.toDense`, one kernel for
both orientations; where a size does not fit a `USize` the entries are the searches). It is `@[inline]` and generic
in `X`, so that a caller specialises it. -/
@[inline] def toDenseImpl (A : SparseMatrix o X I J) : X^[I, J] :=
  Internal.toDense A.layout (o.outerStride nJ) (o.innerStride nJ) (Lemmas.position_lt A)
    (fun ij => o.outerIndex (toFin ij.1) (toFin ij.2)) (fun ij => o.innerIndex (toFin ij.1) (toFin ij.2))
    (Lemmas.position_eq_iff A)

/-! ### Proof obligations

The scatter has the entries `A[i, j]`: it is the formula `Internal.toDenseFormula`, the entries by search. -/

/-- Compiled code runs `toDense` as `toDenseImpl`. -/
@[csimp] theorem Lemmas.toDense_eq_toDenseImpl : @toDense = @toDenseImpl := by
  funext o X I J Ks K nX nI nJ _ _ _ _ _ _ A
  rw [toDenseImpl, Internal.toDense_eq, Internal.toDenseFormula]
  rfl

attribute [irreducible] toDense

end Get

/-! ### Rows, columns and constructions

`row` of a matrix by rows and `col` of a matrix by columns copy one segment (`CompressedLayout.segment`, no search);
`toSparseVector` reads a matrix by rows as a sparse vector over `I × J` (its linear pattern is sorted). The
constructions are generic in the orientation and run, at each orientation, one construction: by rows the layout of the
linear pattern (`CompressedLayout.ofLinear`); by columns the rows layout compressed by the inner index
(`CompressedLayout.compressByInner`, a counting sort) for `ofSparseVector` and `ofDense`, and for `ofCoo` the rows
construction of the swapped entries (`CooTensor.transpose`), read by columns. -/

section Constructions

variable [HasDefaultFlatRepr K Ks] [Zero X]

/-- The row `i` of a matrix by rows as a sparse vector over `J`, copied: the column indices of the stored entries of
the row and their values, `O(entries of the row)`, no search. -/
def row (A : CsrMatrix X I J) (i : I) : SparseVector X J :=
  A.layout.segment (toFin i)

/-- The column `j` of a matrix by columns as a sparse vector over `I`, copied: the row indices of the stored entries
of the column and their values, `O(entries of the column)`, no search. -/
def col (A : CscMatrix X I J) (j : J) : SparseVector X I :=
  A.layout.segment (toFin j)

/-- A matrix by rows as a sparse vector over `I × J`: the row-major linear positions `toFin j + nJ * toFin i` of the
stored entries (sorted), and the same values. -/
def toSparseVector (A : CsrMatrix X I J) : SparseVector X (I × J) :=
  ⟨A.pattern.toLinear, A.values⟩

/-- The matrix of a sparse vector over `I × J`: the linear position `v` of an entry is the column `v % nJ` of the row
`v / nJ`. By rows the layout of the linear pattern (`CompressedLayout.ofLinear`); by columns that layout compressed
by the inner index (`CompressedLayout.compressByInner`, a counting sort by the column). -/
@[inline] def ofSparseVector (v : SparseVector X (I × J)) : SparseMatrix o X I J :=
  match o with
  | .rows => ⟨CompressedLayout.ofLinear v.pattern v.values⟩
  | .cols => ⟨(CompressedLayout.ofLinear (nOuter := nI) (nInner := nJ) v.pattern v.values).compressByInner⟩

/-- The matrix of the entries of `x` that are not `0` (`!(x[i, j] == 0)`): `ofSparseVector (SparseVector.ofDense x)`.
For `Float64` the entries `-0.0` are dropped and `NaN` is kept, as in `SparseVector.ofDense`. -/
def ofDense [BEq X] (x : X^[I, J]) : SparseMatrix o X I J :=
  ofSparseVector (SparseVector.ofDense x)

/-- The matrix of a COO tensor over `I × J`: the entries are summed and sorted by position (`CooTensor.toSparseVector`),
then read as a matrix. By rows `ofSparseVector x.toSparseVector`; by columns the matrix by rows of the entries with
swapped positions (`CooTensor.transpose`, so sorted by column), whose layout is the matrix by columns. The stored
positions are those that have an entry, whatever its sum is. -/
@[inline] def ofCoo [Add X] (x : CooTensor X (I × J)) : SparseMatrix o X I J :=
  match o with
  | .rows => ofSparseVector x.toSparseVector
  | .cols => ⟨(ofSparseVector x.transpose.toSparseVector : CsrMatrix X J I).layout⟩

end Constructions

/-! ### The folds

`foldRow A i init f` folds the stored entries of the row `i`, `foldCol A j init f` those of the column `j`, and
`foldStored A init f` all of them; the entries come in increasing stored position, so the additions of a fold that
adds happen in that order (at floats the fold is the specification of a sequential evaluation). By rows the row is
a segment of the layout (`CompressedLayout.foldSegment`) and the column the entries of one inner index
(`CompressedLayout.foldInner`, one pass over the stored entries); by columns the converse. They are `@[inline]`, so
that at a literal orientation the layout fold, `@[specialize]`, is compiled for the caller's `f`. -/

section Fold

variable {σ : Type y}

/-- Fold `f` over the stored entries of the row `i`: `f acc j v` for the column `j` and the value `v` of every
stored entry of the row, in increasing stored position. -/
@[inline] def foldRow (A : SparseMatrix o X I J) (i : I) (init : σ) (f : σ → J → X → σ) : σ :=
  match o, A with
  | .rows, A => A.layout.foldSegment (toFin i) init fun acc n v => f acc (fromFin n) v
  | .cols, A => A.layout.foldInner (toFin i) init fun acc s v => f acc (fromFin s) v

/-- Fold `f` over the stored entries of the column `j`: `f acc i v` for the row `i` and the value `v` of every
stored entry of the column, in increasing stored position. -/
@[inline] def foldCol (A : SparseMatrix o X I J) (j : J) (init : σ) (f : σ → I → X → σ) : σ :=
  match o, A with
  | .rows, A => A.layout.foldInner (toFin j) init fun acc s v => f acc (fromFin s) v
  | .cols, A => A.layout.foldSegment (toFin j) init fun acc n v => f acc (fromFin n) v

/-- Fold `f` over all the stored entries, in stored order (segment by segment, and in increasing position within a
segment): `f acc i j v` for the row `i`, the column `j` and the value `v` of every stored entry. -/
@[inline] def foldStored (A : SparseMatrix o X I J) (init : σ) (f : σ → I → J → X → σ) : σ :=
  A.layout.foldStored init fun acc a b v => f acc (fromFin (o.rowIndex a b)) (fromFin (o.colIndex a b)) v

end Fold

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

/-- The matrix with no stored entry. -/
instance : Zero (SparseMatrix o X I J) := ⟨⟨0⟩⟩

/-- `c • A` has the pattern of `A` and the values `c • A.values`. -/
instance : SMul K (SparseMatrix o X I J) := ⟨fun c A => ⟨c • A.layout⟩⟩

/-- `-A` has the pattern of `A` and the values `-A.values`. -/
instance : Neg (SparseMatrix o X I J) := ⟨fun A => ⟨-A.layout⟩⟩

/-- The sum of two matrices with the same pattern: the pattern of `A` and the sum of the values. -/
def addSamePattern (A B : SparseMatrix o X I J) (h : A.pattern = B.pattern) : SparseMatrix o X I J :=
  ⟨A.layout.addSamePattern B.layout h⟩

end Ops

/-! ### Foreign code

The arrays for C kernels, in the layout of SuiteSparse's compressed column format `cs` (a `CscMatrix` directly, a
`CsrMatrix` as the `cs` of its transpose: its row pointers are the column pointers of the transpose).
`pointersBuffer W` and `indicesBuffer W` hand out the segment pointers and the inner indices as `Buffer UInt32`
(`cs_di`) or `Buffer UInt64` (`cs_dl`) (`CompressedPattern.pointersBuffer`), `valuesData` is the flat data of the
values, and `ofBuffers` wraps foreign arrays without a copy and checks the invariant (`mk?`). -/

section Foreign

open IndexArray (IndexWord)

/-- The segment pointers (row pointers by rows, column pointers by columns) as words of `W`. For foreign code. -/
abbrev pointersBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : SparseMatrix o X I J) (h : A.nnz < IndexWord.bound W) : Buffer W :=
  A.pattern.pointersBuffer W h

/-- The inner indices (column indices by rows, row indices by columns) as words of `W`. For foreign code. -/
abbrev indicesBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : SparseMatrix o X I J) (h : o.inner nI nJ ≤ IndexWord.bound W) : Buffer W :=
  A.pattern.indicesBuffer W h

/-- The flat data of the values: `Buffer Float64` at `Float64`, `values[k]` at the position `k`. For foreign
code. -/
abbrev valuesData (A : SparseMatrix o X I J) : Ks := A.values.data

/-- The matrix of foreign arrays of words of `W` (segment pointers, inner indices) and values, wrapped without a
copy for the arrays of indices, if they satisfy the invariant. Like `mk?`, it is called with an expected type or
with `(o := …)`. -/
def ofBuffers {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W] {k : Nat}
    (pointers : Buffer W) (hp : pointers.size = o.outer nI nJ + 1) (indices : Buffer W) (hi : indices.size = k)
    (values : X^[k]) : Option (SparseMatrix o X I J) :=
  mk? (IndexArray.ofBuffer pointers hp) (IndexArray.ofBuffer indices hi) values

end Foreign

end SparseMatrix

end NumLean
