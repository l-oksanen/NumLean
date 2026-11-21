module

public import NumLean.Tensor.Internal.Compressed.Get
public import NumLean.Sparse.CsrMatrix
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Sparse.Internal.CscMatrix.Dispatch
public import NumLean.Sparse.CooTensorLemmas

/-!
# `CscMatrix X I J`: a matrix in compressed sparse column layout

A matrix with rows of the index type `I` and columns of `J`, stored as in SuiteSparse's CSC: the column
`pointers`, the row `indices` and the `values`. It holds a `CompressedLayout X nJ nI`, the layout of `CsrMatrix`
with the outer index meaning the column and the inner index the row; the invariant of its `CompressedPattern` is
checked data (`mk?` decides the invariant, `ofValid` takes the sortedness of checked `Tensor.Offsets` and
`Tensor.LookupMap` as a proof); `A.pattern` is its pattern. Entries that are not stored are `0`.

* `A[i, j]` (`get`) is the stored value found by binary search in the column `j`, `0` otherwise
  (`Lemmas.getElem_toDense_index`, `Lemmas.getElem_toDense_of_forall_ne`). Compiled code reads through `getImpl`
  (`Lemmas.get_eq_getImpl`, described in `Tensor/Internal/Compressed/Get.lean`).
* `toDense A` is the tensor with the entries `A[i, j]` (`Lemmas.getElem_toDense`); compiled code runs a scatter of
  the values through the stored positions, `O(nI * nJ + nnz)` (`Lemmas.toDense_eq_toDenseImpl`).
* `A.col j` is the column as a `SparseVector X I`, copied. `transpose` and the conversions to and from
  `CsrMatrix` are in `Sparse/Operations.lean`.
* `0`, `c • A`, `-A` and `addSamePattern A B h` act on the values only, as for `CsrMatrix`
  (`Lemmas.toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`).
* `ofCoo x` swaps the positions of the entries (`CooTensor.transpose`) and applies `CsrMatrix.ofCoo`
  (`Lemmas.toDense_ofCoo`); `toCoo A` lists the stored entries at their row-major positions
  (`Lemmas.toDense_toCoo`), in the order of the columns.

* `pointersBuffer`, `indicesBuffer`, `valuesData` and `ofBuffers` hand the arrays to foreign code (SuiteSparse's `cs_di`,
  `cs_dl`) and wrap foreign arrays.

The theorems are in `Sparse/CscMatrixLemmas.lean`, namespace `CscMatrix.Lemmas`; only the proof obligations of the
`@[csimp]` lemmas are here.
-/

@[expose] public section

namespace NumLean

universe u v w

/-- A matrix with rows of type `I` and columns of type `J` in compressed sparse column layout: the column
pointers, the row indices and the values. Entries that are not stored are `0`. -/
structure CscMatrix (X : Type u) (I : Type v) (J : Type w)
    {Ks : Type} {K : Type} {nX nI nJ : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ] where
  /-- The column pointers, the row indices and the values. -/
  layout : CompressedLayout X nJ nI

section Matrix

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

namespace CscMatrix

/-- The pointers and the row indices of the stored entries. -/
abbrev pattern (A : CscMatrix X I J) : CompressedPattern nJ nI := A.layout.pattern

/-- The stored values, `values[k]` at the position `k` of the column `outer k`. -/
abbrev values (A : CscMatrix X I J) : X^[A.pattern.nnz] := A.layout.values

/-- The number of stored entries. -/
abbrev nnz (A : CscMatrix X I J) : Nat := A.pattern.nnz

/-- The start of every column, and `nnz` at the end. -/
abbrev pointers (A : CscMatrix X I J) : Tensor.Offsets nJ A.nnz := A.pattern.pointers

/-- The row index of every stored entry. -/
abbrev indices (A : CscMatrix X I J) : Tensor.LookupMap A.nnz nI := A.pattern.indices

/-- The matrix with the column pointers `pointers`, the row indices `indices` and the values `values`, if
they satisfy the invariant: pointers monotone from `0` to `nnz`, indices below `nI` and strictly
increasing in every column. -/
def mk? {k : Nat} (pointers : IndexArray (nJ + 1)) (indices : IndexArray k)
    (values : X^[k]) : Option (CscMatrix X I J) :=
  (CompressedLayout.mk? (nInner := nI) pointers indices values).map (⟨·⟩)

/-- The matrix of checked pointers and indices that are increasing in every column, given as a proof. -/
def ofValid {k : Nat} (pointers : Tensor.Offsets nJ k) (indices : Tensor.LookupMap k nI)
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    CscMatrix X I J :=
  ⟨⟨⟨k, pointers, indices, h⟩, values⟩⟩

section Get

variable [Zero X]

/-- The entry at `(i, j)`: the stored value if `i` is stored in the column `j`, found by binary search
in the column, and `0` otherwise (`Lemmas.getElem_toDense_index`, `Lemmas.getElem_toDense_of_forall_ne`). -/
def get (A : CscMatrix X I J) (i : I) (j : J) : X :=
  A.layout.get (toFin j) (toFin i)

/-- `A.get i j` with borrowed arguments: the branch of `getImpl` where the size test fails (the body of `get`
written out as more than one call, so that its specialisation stays a call and a caller's loop does not count
references to the matrix). -/
@[noinline] def Internal.getCold (A : @& CscMatrix X I J) (i : @& I) (j : @& J) : X :=
  Tensor.Internal.entry A.values (A.pattern.find (toFin j) (toFin i).1)

/-- The run-time body of `get` (`Lemmas.get_eq_getImpl`): the search of the column and the value read on machine
words (`CompressedLayout.Internal.getUSize`), where the sizes fit a word (`getFit`), and the `Nat` search
`Internal.getCold` elsewhere. Described in `Tensor/Internal/Compressed/Get.lean`. -/
@[inline] def getImpl (A : CscMatrix X I J) (i : I) (j : J) : X :=
  if h : CompressedLayout.Internal.getFit A.layout then
    CompressedLayout.Internal.getUSize A.layout (CompressedLayout.Internal.getFit_spec h)
      (IndexType.toUSize j)
      (IndexType.toNat_toUSize_lt j (CompressedLayout.Internal.getFit_spec h).1)
      (IndexType.toUSize i) (IndexType.toNat_toUSize_lt i (CompressedLayout.Internal.getFit_spec h).2.2.2)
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
    show A.layout.get (toFin j) (toFin i) = _
    congr 1 <;> apply Fin.ext
    · exact (IndexType.toNat_toUSize_of_lt j hfit.1).symm
    · exact (IndexType.toNat_toUSize_of_lt i hfit.2.2.2).symm
  · exact CompressedLayout.Lemmas.get_eq_entry _ _ _

instance : GetElem (CscMatrix X I J) (I × J) X (fun _ _ => True) where
  getElem A ij _ := A.get ij.1 ij.2

/-- The dense matrix with the entries `A[i, j]` (`Lemmas.getElem_toDense`). Compiled code runs `toDenseImpl`
(`Lemmas.toDense_eq_toDenseImpl`): a scatter of the values into zeros through the row-major positions
`toFin j + nJ * toFin i` of the stored entries, `O(nI * nJ + nnz)` instead of `nI * nJ` searches. -/
def toDense (A : CscMatrix X I J) : X^[I, J] :=
  Tensor.ofFn fun ij => A[ij.1, ij.2]

/-- The run-time body of `toDense` (`Lemmas.toDense_eq_toDenseImpl`): the scatter of the values through the
row-major positions of the stored entries (`CompressedPattern.Internal.linearCompiled`, compiled). The
positions are distinct but not sorted, so the kernel needs only the distinctness. It is `@[inline]` and
generic in `X`, so that a caller specialises it; where a size does not fit a `USize` the entries are the
searches. -/
@[inline] def toDenseImpl (A : CscMatrix X I J) : X^[I, J] :=
  Internal.toDense A.layout

/-! ### Proof obligations

The scatter has the entries `A[i, j]`: it is `Internal.toDenseFormula`, the entries are the searches. -/

/-- Compiled code runs `toDense` as `toDenseImpl`. -/
@[csimp] theorem Lemmas.toDense_eq_toDenseImpl : @toDense = @toDenseImpl := by
  funext X I J Ks K nX nI nJ _ _ _ _ _ _ A
  refine Tensor.Lemmas.ext fun ij => ?_
  rw [toDense, toDenseImpl, Tensor.Lemmas.getElem_ofFn, Internal.toDense]
  refine Eq.trans ?_ (congrArg (fun t => t[ij])
    (IndexArray.Internal.withStorage_eq _ _ _ _)).symm
  rw [Internal.toDenseFormula, Tensor.Lemmas.getElem_ofFn]
  rfl

attribute [irreducible] toDense

/-- The column `j` as a sparse vector over `I`, copied: the row indices of the stored entries of the
column and their values, `O(entries of the column)`, no search (`Lemmas.getElem_col`). -/
def col [HasDefaultFlatRepr K Ks] (A : CscMatrix X I J) (j : J) : SparseVector X I :=
  A.layout.segment (toFin j)

/-- The matrix of a COO tensor over `I × J`: the entries are summed and sorted column-major by one
`CooTensor.toSparseVector` of the entries with swapped positions (`CooTensor.transpose`), and read as a CSC
matrix, the transpose of the CSR matrix of the swapped entries (`Lemmas.toDense_ofCoo`). -/
def ofCoo [Add X] (x : CooTensor X (I × J)) : CscMatrix X I J :=
  ⟨(CsrMatrix.ofCoo x.transpose).layout⟩

end Get

/-- The stored entries as a COO tensor over `I × J`: the entry `k` is `values[k]` at the row-major
position `toFin j + nJ * toFin i` of the entry (row `i = indices[k]`, column `j = outer k`). It is the
`CooTensor.transpose` of the entries of the same layout read as a CSR matrix over `J × I`
(`CsrMatrix.toCoo`). The positions are distinct, not sorted (`Lemmas.toDense_toCoo`). -/
def toCoo (A : CscMatrix X I J) : CooTensor X (I × J) :=
  (CsrMatrix.toCoo (⟨A.layout⟩ : CsrMatrix X J I)).transpose

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

/-- The matrix with no stored entry. -/
instance : Zero (CscMatrix X I J) := ⟨⟨0⟩⟩

/-- `c • A` has the pattern of `A` and the values `c • A.values`. -/
instance : SMul K (CscMatrix X I J) := ⟨fun c A => ⟨c • A.layout⟩⟩

/-- `-A` has the pattern of `A` and the values `-A.values`. -/
instance : Neg (CscMatrix X I J) := ⟨fun A => ⟨-A.layout⟩⟩

/-- The sum of two matrices with the same pattern: the pattern of `A` and the sum of the values
(`Lemmas.toDense_addSamePattern`). -/
def addSamePattern (A B : CscMatrix X I J) (h : A.pattern = B.pattern) : CscMatrix X I J :=
  ⟨A.layout.addSamePattern B.layout h⟩

end Ops

/-! ### Foreign code

The arrays for C kernels, in the layout of SuiteSparse's compressed column format `cs` (`CscMatrix` directly).
`pointersBuffer W` and `indicesBuffer W` hand out the column pointers and the row indices as `Buffer UInt32` (`cs_di`) or
`Buffer UInt64` (`cs_dl`) (`CompressedPattern.pointersBuffer`), `valuesData` is the flat data of the values, and
`ofBuffers` wraps foreign arrays without a copy and checks the invariant (`mk?`). The law of `valuesData` is
`Lemmas.size_valuesData`. -/

section Foreign

open IndexArray (IndexWord)

/-- The column pointers as words of `W`. For foreign code. -/
abbrev pointersBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : CscMatrix X I J) (h : A.nnz < IndexWord.bound W) : Buffer W :=
  A.pattern.pointersBuffer W h

/-- The row indices as words of `W`. For foreign code. -/
abbrev indicesBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : CscMatrix X I J) (h : nI ≤ IndexWord.bound W) : Buffer W :=
  A.pattern.indicesBuffer W h

/-- The flat data of the values: `Buffer Float64` at `Float64`, `values[k]` at the position `k`. For foreign code. -/
abbrev valuesData (A : CscMatrix X I J) : Ks := A.values.data

/-- The matrix of foreign arrays of words of `W` (column pointers, row indices) and values, wrapped without a copy for
the arrays of indices, if they satisfy the invariant. -/
def ofBuffers {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W] {k : Nat}
    (pointers : Buffer W) (hp : pointers.size = nJ + 1) (indices : Buffer W) (hi : indices.size = k)
    (values : X^[k]) : Option (CscMatrix X I J) :=
  mk? (IndexArray.ofBuffer pointers hp) (IndexArray.ofBuffer indices hi) values

end Foreign

end CscMatrix

end Matrix

end NumLean
