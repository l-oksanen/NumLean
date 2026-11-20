module

public import NumLean.Tensor.Internal.Compressed.Get
public import NumLean.Sparse.CsrMatrix
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Sparse.Internal.CscMatrix.ToDense
public import NumLean.Sparse.CooTensorLemmas

/-!
# `CscMatrix X I J`: a matrix in compressed sparse column layout

A matrix with rows of the index type `I` (`nI` rows) and columns of `J` (`nJ` columns) is stored as in
SuiteSparse's CSC: three flat arrays, the column `pointers` (`nJ + 1` entries), the row `indices` and
the `values` (`nnz` entries each). The column `c` is the stored positions
`pointers[c] ≤ k < pointers[c + 1]`, and `values[k]` is the entry at the row `indices[k]`. Entries that
are not stored are `0`.

## The same layout as `CsrMatrix`

`CscMatrix X I J` holds a `CompressedLayout X nJ nI`: the layout of `CsrMatrix` with the outer index
meaning the column and the inner index the row. Its invariant is the one of `CompressedPattern`
(pointers monotone from `0` to `nnz`, indices below `nI` and strictly increasing within each column), a
checked invariant of data, not part of a type. There is one type `CscMatrix X I J`, and
`A.pattern = B.pattern` says that two matrices store the same positions. No statement and no
signature mentions the width of the index words.

## `transpose` and CSR ↔ CSC

`CsrMatrix.transpose` and `CscMatrix.transpose` re-read the same layout (no data moved), and
`toCsc`/`toCsr` are the real conversions: `NumLean/Sparse/CsrCscConversion.lean`.

## `col`

`A.col j` is the column `j` as a `SparseVector X I`: the stored row indices and values of the column,
copied (`O(entries of the column)`), as `CsrMatrix.row`.

## From and to COO

`ofCoo x` swaps the positions of the entries of the `CooTensor` (`p = j + nJ * i` to `i + nI * j`,
`CooTensor.transpose`, one compiled `IndexArray.map`) and applies `CsrMatrix.ofCoo`, so there is one
`compress` and the entries come out in column-major order; its `toDense` is that of the COO tensor, for
every `X` (`toDense_ofCoo`). `toCoo A` lists the stored entries at their row-major positions of `I × J`
(not sorted: the entries follow the columns). `toDense_toCoo` (`CsrCscConversion.lean`) needs the flat laws of `X`, as
`CsrMatrix.toDense_toCoo`.

## The values of a fixed pattern

`0`, `c • A`, `-A` and `addSamePattern A B h` (`h : A.pattern = B.pattern`) act on the values only, as for
`CsrMatrix` (the same operations of the layout), with `toDense_zero`, `toDense_smul`, `toDense_neg` and
`toDense_addSamePattern`; no `AddMonoidOps`/`Module` instance, for the reason given there.

## `A[i, j]` and `toDense`

`A[i, j]` is the stored value if `i` is stored in the column `j`, found by binary search in the
column, and `0` otherwise. Compiled code reads through `getImpl` (`@[csimp]`), on machine words as for
`CsrMatrix`. `toDense A : Tensor X (I × J)` has the entries `A[i, j]`
(`getElem_toDense`); compiled code runs `toDenseImpl` (`Lemmas.toDense_eq_toDenseImpl`), a scatter of the values
through the positions `positionsCompiled 1 nJ` (the position of `(i, j)` is `toFin j + nJ * toFin i`): distinct,
but not sorted.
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
abbrev values (A : CscMatrix X I J) : Tensor X (Fin A.pattern.nnz) := A.layout.values

/-- The number of stored entries. -/
abbrev nnz (A : CscMatrix X I J) : Nat := A.pattern.nnz

/-- The start of every column, and `nnz` at the end. -/
abbrev pointers (A : CscMatrix X I J) : IndexArray (nJ + 1) := A.pattern.pointers

/-- The row index of every stored entry. -/
abbrev indices (A : CscMatrix X I J) : IndexArray A.nnz := A.pattern.indices

/-- The matrix with the column pointers `pointers`, the row indices `indices` and the values `values`, if
they satisfy the invariant: pointers monotone from `0` to `nnz`, indices below `nI` and strictly
increasing in every column. -/
def mk? {k : Nat} (pointers : IndexArray (nJ + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) : Option (CscMatrix X I J) :=
  (CompressedLayout.mk? (nInner := nI) pointers indices values).map (⟨·⟩)

/-- The matrix of arrays that satisfy the invariant, given as a proof. -/
def ofValid {k : Nat} (pointers : IndexArray (nJ + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) (h : CompressedPattern.Valid nI pointers indices) :
    CscMatrix X I J :=
  ⟨⟨CompressedPattern.ofValid pointers indices h, values⟩⟩

section Get

variable [Zero X]

/-- The entry at `(i, j)`: the stored value if `i` is stored in the column `j`, found by binary search
in the column, and `0` otherwise. -/
def get (A : CscMatrix X I J) (i : I) (j : J) : X :=
  A.layout.get (toFin j) (toFin i)

/-- `A.get i j` taking its arguments borrowed: the branch of `getImpl` where the size test fails. It is the
body of `get` written out (more than one call), so that its specialisation stays a call: a specialisation
that is one call is inlined into the caller, and `CompressedLayout.get` takes the layout owned, so a caller's
loop would count references to the matrix. The index conversions `toFin` are in it, out of the caller. -/
@[noinline] def Internal.getCold (A : @& CscMatrix X I J) (i : @& I) (j : @& J) : X :=
  Tensor.Internal.entry A.values (A.pattern.find (toFin j) (toFin i).1)

/-- The run-time body of `get` (`get_eq_getImpl`): the indices go through `IndexType.toUSize`, and the
search of the column and the value read run on machine words (`CompressedLayout.Internal.getUSize`: one match on
the storage of the pointers and one on the storage of the indices, a bisection on `USize` positions over
unboxed entries, `HasFlatRepr.uget` of the value, no allocation). The sizes are tested by `getFit`: `fitsWord`
of the storages of the values, the pointers and the indices (the constant `true` in compiled code) and one
comparison of scalars on the inner dimension `nI`; where that test fails, the
`Nat` search of `get` (`Internal.getCold`) runs. Every argument is read, none consumed. -/
@[inline] def getImpl (A : CscMatrix X I J) (i : I) (j : J) : X :=
  if h : CompressedLayout.Internal.getFit A.layout then
    CompressedLayout.Internal.getUSize A.layout (CompressedLayout.Internal.getFit_spec h)
      (IndexType.toUSize j)
      (IndexType.toNat_toUSize_lt j (CompressedLayout.Internal.getFit_spec h).1)
      (IndexType.toUSize i) (IndexType.toNat_toUSize_lt i (CompressedLayout.Internal.getFit_spec h).2.2.2)
  else Internal.getCold A i j

/-- Compiled code reads `A[i, j]` through `getImpl`. -/
@[csimp] theorem get_eq_getImpl : @get = @getImpl := by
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

theorem getElem_eq_get (A : CscMatrix X I J) (i : I) (j : J) : A[(i, j)] = A.get i j := rfl

/-- The dense matrix with the entries `A[i, j]` (`getElem_toDense`). Compiled code runs `toDenseImpl`
(`Lemmas.toDense_eq_toDenseImpl`): a scatter of the values into zeros through the row-major positions
`toFin j + nJ * toFin i` of the stored entries, `O(nI * nJ + nnz)` instead of `nI * nJ` searches. -/
def toDense (A : CscMatrix X I J) : Tensor X (I × J) :=
  Tensor.ofFn fun ij => A[ij.1, ij.2]

/-- The run-time body of `toDense` (`Lemmas.toDense_eq_toDenseImpl`): the scatter of the values through the
row-major positions of the stored entries (`CompressedPattern.Internal.positionsCompiled`, compiled). The
positions are distinct but not sorted, so the kernel needs only the distinctness. It is `@[inline]` and
generic in `X`, so that a caller specialises it; where a size does not fit a `USize` the entries are the
searches. -/
@[inline] def toDenseImpl (A : CscMatrix X I J) : Tensor X (I × J) :=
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

/-! ### Laws of `toDense` -/

/-- The dense matrix has the entries of the sparse one. -/
@[simp] theorem getElem_toDense (A : CscMatrix X I J) (i : I) (j : J) :
    (toDense A)[(i, j)] = A[(i, j)] :=
  Tensor.Lemmas.getElem_ofFn _ _

/-- The entry of the dense matrix at a stored position `k` of the column `c` is `values[k]`. -/
theorem getElem_toDense_index (A : CscMatrix X I J) (c : Fin nJ) (k : Fin A.nnz)
    (h1 : A.pattern.start c ≤ k.1) (h2 : k.1 < A.pattern.stop c) :
    (toDense A)[((fromFin ⟨A.indices[k], A.pattern.bounded k⟩ : I), (fromFin c : J))] =
      A.values[k] := by
  rw [getElem_toDense, getElem_eq_get, get, IndexType.toFin_fromFin, IndexType.toFin_fromFin]
  exact CompressedLayout.Internal.get_eq_values A.layout c k h1 h2 (A.pattern.bounded k)

/-- A position with no stored entry in its column holds `0`: no stored entry of the column `toFin j` has
the row index `toFin i`. -/
theorem getElem_toDense_of_forall_ne (A : CscMatrix X I J) (i : I) (j : J)
    (h : ∀ k : Fin A.nnz, A.pattern.start (toFin j) ≤ k.1 → k.1 < A.pattern.stop (toFin j) →
      A.indices[k] ≠ (toFin i).1) : (toDense A)[(i, j)] = 0 := by
  rw [getElem_toDense, getElem_eq_get, get]
  exact CompressedLayout.Internal.get_eq_zero A.layout _ _ h

attribute [irreducible] toDense

/-- The column `j` as a sparse vector over `I`, copied: the row indices of the stored entries of the
column and their values, `O(entries of the column)`, no search. -/
def col [HasDefaultFlatRepr K Ks] (A : CscMatrix X I J) (j : J) : SparseVector X I :=
  A.layout.segment (toFin j)

/-- The entry of the column `j` at `i` is `A[i, j]`. -/
theorem getElem_col [HasDefaultFlatRepr K Ks] (A : CscMatrix X I J) (i : I) (j : J) :
    (A.col j : SparseVector X I)[i] = A[(i, j)] :=
  CompressedLayout.Lemmas.getElem_segment A.layout (toFin j) i

/-- The dense vector of the column `j` is the column `j` of the dense matrix. -/
theorem getElem_toDense_col [HasDefaultFlatRepr K Ks] (A : CscMatrix X I J) (i : I) (j : J) :
    (SparseVector.toDense (A.col j : SparseVector X I))[i] = (toDense A)[(i, j)] := by
  rw [SparseVector.Lemmas.getElem_toDense, getElem_col, getElem_toDense]

/-- The matrix of a COO tensor over `I × J`: the entries are summed and sorted column-major by one
`CooTensor.compress` of the entries with swapped positions (`CooTensor.transpose`), and read as a CSC
matrix, the transpose of the CSR matrix of the swapped entries (`ofCoo_eq_transpose`). -/
def ofCoo [Add X] (x : CooTensor X (I × J)) : CscMatrix X I J :=
  ⟨(CsrMatrix.ofCoo x.transpose).layout⟩

/-- The dense matrix of `ofCoo x` is the dense tensor of `x`, with the sum of the entries at each
position in stored order from `0`: exact, for every `X`. -/
theorem toDense_ofCoo [Add X] (x : CooTensor X (I × J)) : toDense (ofCoo x) = CooTensor.toDense x :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    calc (toDense (ofCoo x))[(i, j)] =
          (CsrMatrix.toDense (CsrMatrix.ofCoo x.transpose))[(j, i)] := by
            rw [getElem_toDense, CsrMatrix.getElem_toDense]; rfl
      _ = (CooTensor.toDense x.transpose)[(j, i)] := by rw [CsrMatrix.toDense_ofCoo]
      _ = (CooTensor.toDense x)[(i, j)] := CooTensor.Lemmas.getElem_toDense_transpose x j i

end Get

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

/-- The matrix with no stored entry. -/
instance : Zero (CscMatrix X I J) := ⟨⟨0⟩⟩

/-- `c • A` has the pattern of `A` and the values `c • A.values`. -/
instance : SMul K (CscMatrix X I J) := ⟨fun c A => ⟨c • A.layout⟩⟩

/-- `-A` has the pattern of `A` and the values `-A.values`. -/
instance : Neg (CscMatrix X I J) := ⟨fun A => ⟨-A.layout⟩⟩

/-- The sum of two matrices with the same pattern: the pattern of `A` and the sum of the values. -/
def addSamePattern (A B : CscMatrix X I J) (h : A.pattern = B.pattern) : CscMatrix X I J :=
  ⟨A.layout.addSamePattern B.layout h⟩

omit [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] in
theorem toDense_zero [Zero X] [Zero K] [HasFlatRepr.LawfulZero X Ks] :
    toDense (0 : CscMatrix X I J) = 0 :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_zero]
    exact CompressedLayout.Lemmas.get_zero (toFin j) (toFin i)

variable [Zero X] [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem toDense_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (c : K) (A : CscMatrix X I J) :
    toDense (c • A) = c • toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_smul, getElem_toDense]
    exact CompressedLayout.Lemmas.get_smul c A.layout (toFin j) (toFin i)

theorem toDense_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (A : CscMatrix X I J) :
    toDense (-A) = -toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_neg, getElem_toDense]
    exact CompressedLayout.Lemmas.get_neg A.layout (toFin j) (toFin i)

theorem toDense_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (A B : CscMatrix X I J)
    (h : A.pattern = B.pattern) : toDense (A.addSamePattern B h) = toDense A + toDense B :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense]
    exact CompressedLayout.Lemmas.get_addSamePattern A.layout B.layout h (toFin j) (toFin i)

end Ops

/-- The stored entries as a COO tensor over `I × J`: the entry `k` is `values[k]` at the row-major
position `toFin j + nJ * toFin i` of the entry (row `i = indices[k]`, column `j = outer k`). It is the
`CooTensor.transpose` of the entries of the same layout read as a CSR matrix over `J × I`
(`CsrMatrix.toCoo`). The positions are distinct, not sorted. -/
def toCoo (A : CscMatrix X I J) : CooTensor X (I × J) :=
  (CsrMatrix.toCoo (⟨A.layout⟩ : CsrMatrix X J I)).transpose

end CscMatrix

end Matrix

end NumLean
