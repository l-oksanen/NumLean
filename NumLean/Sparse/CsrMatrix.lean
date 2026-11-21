module

public import NumLean.Sparse.SparseVector
public import NumLean.Tensor.Compressed
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.Internal.Compressed.Get
public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.Internal.CsrMatrix.Linear
public import NumLean.Sparse.Internal.CsrMatrix.Linear
public import NumLean.Sparse.Internal.Compressed.Segment

/-!
# `CsrMatrix X I J`: a matrix in compressed sparse row layout

A matrix with rows of the index type `I` and columns of `J`, stored as in SuiteSparse's CSR: the row
`pointers`, the column `indices` and the `values`. It holds a `CompressedLayout X nI nJ`
(`Tensor/Compressed.lean`), which `CscMatrix` shares with the outer index meaning the column; the invariant of
its `CompressedPattern` is checked data (`mk?` decides the invariant, `ofValid` takes the sortedness of checked
`Tensor.Offsets` and `Tensor.LookupMap` as a proof). Entries that are not stored are `0`.

* `A[i, j]` (`get`) is the stored value found by binary search in the row `i`, `0` otherwise
  (`Lemmas.getElem_toDense_index`, `Lemmas.getElem_toDense_of_forall_ne`). Compiled code reads through `getImpl`
  (`Lemmas.get_eq_getImpl`, described in `Tensor/Internal/Compressed/Get.lean`).
* `toDense A` is the tensor with the entries `A[i, j]` (`Lemmas.getElem_toDense`); compiled code runs the scatter
  of `toSparseVector A`, `O(nI * nJ + nnz)` (`Lemmas.toDense_eq_toDenseImpl`, `Lemmas.toDense_toSparseVector`).
* `toSparseVector A` is the matrix as a sparse vector over `I × J` (`Lemmas.getElem_toSparseVector`),
  `A.row i` the row as a `SparseVector X J`, copied.
* `0`, `c • A`, `-A` and `addSamePattern A B h` (`h : A.pattern = B.pattern`) act on the values only
  (`Lemmas.toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`). There is no `Module`
  instance: `(0 : K) • A` keeps explicit zeros and two matrices are equal only if their patterns are.
* `ofSparseVector`, `ofDense` and `ofCoo` build a matrix, `toCoo` lists the stored entries.

* `pointersBuffer`, `indicesBuffer`, `valuesData` and `ofBuffers` hand the arrays to foreign code (SuiteSparse's `cs_di`,
  `cs_dl`) and wrap foreign arrays.

The theorems are in `Sparse/CsrMatrixLemmas.lean`, namespace `CsrMatrix.Lemmas`; only the proof obligations of the
`@[csimp]` lemmas are here.
-/

@[expose] public section

namespace NumLean

universe u v w

/-- A matrix with rows of type `I` and columns of type `J` in compressed sparse row layout: the row
pointers, the column indices and the values. Entries that are not stored are `0`. -/
structure CsrMatrix (X : Type u) (I : Type v) (J : Type w)
    {Ks : Type} {K : Type} {nX nI nJ : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ] where
  /-- The row pointers, the column indices and the values. -/
  layout : CompressedLayout X nI nJ

namespace CsrMatrix

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

/-- The pointers and the column indices of the stored entries. -/
abbrev pattern (A : CsrMatrix X I J) : CompressedPattern nI nJ := A.layout.pattern

/-- The stored values, `values[k]` at the position `k` of the row `outer k`. -/
abbrev values (A : CsrMatrix X I J) : X^[A.pattern.nnz] := A.layout.values

/-- The number of stored entries. -/
abbrev nnz (A : CsrMatrix X I J) : Nat := A.pattern.nnz

/-- The start of every row, and `nnz` at the end. -/
abbrev pointers (A : CsrMatrix X I J) : Tensor.Offsets nI A.nnz := A.pattern.pointers

/-- The column index of every stored entry. -/
abbrev indices (A : CsrMatrix X I J) : Tensor.LookupMap A.nnz nJ := A.pattern.indices

/-- The matrix with the row pointers `pointers`, the column indices `indices` and the values `values`,
if they satisfy the invariant: pointers monotone from `0` to `nnz`, indices below `nJ` and strictly
increasing in every row. -/
def mk? {k : Nat} (pointers : IndexArray (nI + 1)) (indices : IndexArray k)
    (values : X^[k]) : Option (CsrMatrix X I J) :=
  (CompressedLayout.mk? (nInner := nJ) pointers indices values).map (⟨·⟩)

/-- The matrix of checked pointers and indices that are increasing in every row, given as a proof. -/
def ofValid {k : Nat} (pointers : Tensor.Offsets nI k) (indices : Tensor.LookupMap k nJ)
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    CsrMatrix X I J :=
  ⟨⟨⟨k, pointers, indices, h⟩, values⟩⟩

section Get

variable [Zero X]

/-- The entry at `(i, j)`: the stored value if `j` is stored in the row `i`, found by binary search in
the row, and `0` otherwise (`Lemmas.getElem_toDense_index`, `Lemmas.getElem_toDense_of_forall_ne`). -/
def get (A : CsrMatrix X I J) (i : I) (j : J) : X :=
  A.layout.get (toFin i) (toFin j)

/-- `A.get i j` with borrowed arguments: the branch of `getImpl` where the size test fails (the body of `get`
written out as more than one call, so that its specialisation stays a call and a caller's loop does not count
references to the matrix). -/
@[noinline] def Internal.getCold (A : @& CsrMatrix X I J) (i : @& I) (j : @& J) : X :=
  Tensor.Internal.entry A.values (A.pattern.find (toFin i) (toFin j).1)

/-- The run-time body of `get` (`Lemmas.get_eq_getImpl`): the search of the row and the value read on machine
words (`CompressedLayout.Internal.getUSize`), where the sizes fit a word (`getFit`), and the `Nat` search
`Internal.getCold` elsewhere. Described in `Tensor/Internal/Compressed/Get.lean`. -/
@[inline] def getImpl (A : CsrMatrix X I J) (i : I) (j : J) : X :=
  if h : CompressedLayout.Internal.getFit A.layout then
    CompressedLayout.Internal.getUSize A.layout (CompressedLayout.Internal.getFit_spec h)
      (IndexType.toUSize i)
      (IndexType.toNat_toUSize_lt i (CompressedLayout.Internal.getFit_spec h).1)
      (IndexType.toUSize j) (IndexType.toNat_toUSize_lt j (CompressedLayout.Internal.getFit_spec h).2.2.2)
  else Internal.getCold A i j

/-! ### Proof obligations

Compiled code reads `A[i, j]` through `getImpl`. -/

/-- Compiled code reads `A[i, j]` through `getImpl`. -/
@[csimp] theorem Lemmas.get_eq_getImpl : @get = @getImpl := by
  funext X I J Ks K nX nI nJ _ _ _ _ _ _ A i j
  unfold getImpl
  split
  · rename_i h
    have hfit := CompressedLayout.Internal.getFit_spec h
    rw [CompressedLayout.Internal.getUSize_eq]
    show A.layout.get (toFin i) (toFin j) = _
    congr 1 <;> apply Fin.ext
    · exact (IndexType.toNat_toUSize_of_lt i hfit.1).symm
    · exact (IndexType.toNat_toUSize_of_lt j hfit.2.2.2).symm
  · exact CompressedLayout.Lemmas.get_eq_entry _ _ _

instance : GetElem (CsrMatrix X I J) (I × J) X (fun _ _ => True) where
  getElem A ij _ := A.get ij.1 ij.2

/-- The matrix as a sparse vector over `I × J`: the row-major linear positions `toFin j + nJ * toFin i`
of the stored entries, and the same values (`Lemmas.getElem_toSparseVector`). -/
def toSparseVector (A : CsrMatrix X I J) : SparseVector X (I × J) :=
  ⟨A.pattern.toLinear, A.values⟩

/-- The dense matrix with the entries `A[i, j]` (`Lemmas.getElem_toDense`). Compiled code runs `toDenseImpl`
(`Lemmas.toDense_eq_toDenseImpl`): the scatter of `toSparseVector A`, `O(nI * nJ + nnz)` instead of `nI * nJ`
searches. -/
def toDense (A : CsrMatrix X I J) : X^[I, J] :=
  Tensor.ofFn fun ij => A[ij.1, ij.2]

/-- The run-time body of `toDense` (`Lemmas.toDense_eq_toDenseImpl`): the scatter of `toSparseVector A`
(`SparseVector.toDense`). It is `@[inline]` and generic in `X`, so that a caller specialises it. -/
@[inline] def toDenseImpl (A : CsrMatrix X I J) : X^[I, J] :=
  SparseVector.toDense A.toSparseVector

/-! ### Proof obligations

The scatter of `toSparseVector A` has the entries `A[i, j]`. -/

/-- Compiled code runs `toDense` as `toDenseImpl`. -/
@[csimp] theorem Lemmas.toDense_eq_toDenseImpl : @toDense = @toDenseImpl := by
  funext X I J Ks K nX nI nJ _ _ _ _ _ _ A
  refine Tensor.Lemmas.ext fun ij => ?_
  obtain ⟨i, j⟩ := ij
  rw [toDense, toDenseImpl, Tensor.Lemmas.getElem_ofFn, SparseVector.Lemmas.getElem_toDense]
  exact CompressedLayout.Internal.get_toFin_eq_getElem_toLinear A.layout i j

attribute [irreducible] toDense

/-- The row `i` as a sparse vector over `J`, copied: the indices of the stored entries of the row and their
values, `O(entries of the row)`, no search (`Lemmas.getElem_row`). -/
def row [HasDefaultFlatRepr K Ks] (A : CsrMatrix X I J) (i : I) : SparseVector X J :=
  A.layout.segment (toFin i)

/-- The matrix of a sparse vector over `I × J`: the linear position `v` of an entry is the column `v % nJ` of
the row `v / nJ` (`Lemmas.getElem_ofSparseVector`, `Lemmas.toLinear_ofSparseVector`). -/
def ofSparseVector (v : SparseVector X (I × J)) : CsrMatrix X I J :=
  ⟨CompressedLayout.ofLinear v.pattern v.values⟩

/-- The matrix of the entries of `x` that are not `0` (`!(x[i, j] == 0)`), by row, and in each row by
column: `ofSparseVector (SparseVector.ofDense x)` (`Lemmas.toDense_ofDense`). For `Float64` the entries `-0.0`
are dropped and `NaN` is kept, as in `SparseVector.ofDense`. -/
def ofDense [BEq X] (x : X^[I, J]) : CsrMatrix X I J :=
  ofSparseVector (SparseVector.ofDense x)

/-- The matrix of a COO tensor over `I × J`: the entries are summed and sorted by position
(`CooTensor.toSparseVector`), then read as a matrix. The stored positions are those that have an entry,
whatever its sum is (`Lemmas.toDense_ofCoo`). -/
def ofCoo [Add X] (x : CooTensor X (I × J)) : CsrMatrix X I J :=
  ofSparseVector x.toSparseVector

end Get

/-- The stored entries as a COO tensor over `I × J`: the entry `k` is `values[k]` at the row-major
linear position of `toLinear` (`Lemmas.toDense_toCoo`). -/
def toCoo (A : CsrMatrix X I J) : CooTensor X (I × J) :=
  ⟨A.nnz, A.pattern.toLinear.indices, A.values⟩

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

/-- The matrix with no stored entry. -/
instance : Zero (CsrMatrix X I J) := ⟨⟨0⟩⟩

/-- `c • A` has the pattern of `A` and the values `c • A.values`. -/
instance : SMul K (CsrMatrix X I J) := ⟨fun c A => ⟨c • A.layout⟩⟩

/-- `-A` has the pattern of `A` and the values `-A.values`. -/
instance : Neg (CsrMatrix X I J) := ⟨fun A => ⟨-A.layout⟩⟩

/-- The sum of two matrices with the same pattern: the pattern of `A` and the sum of the values
(`Lemmas.toDense_addSamePattern`). -/
def addSamePattern (A B : CsrMatrix X I J) (h : A.pattern = B.pattern) : CsrMatrix X I J :=
  ⟨A.layout.addSamePattern B.layout h⟩

end Ops

/-! ### Foreign code

The arrays for C kernels, in the layout of SuiteSparse's compressed column format `cs` (`CsrMatrix` is the `cs` of its transpose: its row pointers are the column pointers of the transpose).
`pointersBuffer W` and `indicesBuffer W` hand out the row pointers and the column indices as `Buffer UInt32` (`cs_di`) or
`Buffer UInt64` (`cs_dl`) (`CompressedPattern.pointersBuffer`), `valuesData` is the flat data of the values, and
`ofBuffers` wraps foreign arrays without a copy and checks the invariant (`mk?`). The law of `valuesData` is
`Lemmas.size_valuesData`. -/

section Foreign

open IndexArray (IndexWord)

/-- The row pointers as words of `W`. For foreign code. -/
abbrev pointersBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : CsrMatrix X I J) (h : A.nnz < IndexWord.bound W) : Buffer W :=
  A.pattern.pointersBuffer W h

/-- The column indices as words of `W`. For foreign code. -/
abbrev indicesBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : CsrMatrix X I J) (h : nJ ≤ IndexWord.bound W) : Buffer W :=
  A.pattern.indicesBuffer W h

/-- The flat data of the values: `Buffer Float64` at `Float64`, `values[k]` at the position `k`. For foreign code. -/
abbrev valuesData (A : CsrMatrix X I J) : Ks := A.values.data

/-- The matrix of foreign arrays of words of `W` (row pointers, column indices) and values, wrapped without a copy for
the arrays of indices, if they satisfy the invariant. -/
def ofBuffers {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W] {k : Nat}
    (pointers : Buffer W) (hp : pointers.size = nI + 1) (indices : Buffer W) (hi : indices.size = k)
    (values : X^[k]) : Option (CsrMatrix X I J) :=
  mk? (IndexArray.ofBuffer pointers hp) (IndexArray.ofBuffer indices hi) values

end Foreign

end CsrMatrix

end NumLean
