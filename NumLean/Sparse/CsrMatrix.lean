module

public import NumLean.Sparse.SparseVector
public import NumLean.Tensor.Compressed
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.Internal.Compressed.Get
public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.Internal.CsrMatrix.ToDense
public import NumLean.Sparse.Internal.CsrMatrix.Construct
public import NumLean.Sparse.Internal.Compressed.Segment

/-!
# `CsrMatrix X I J`: a matrix in compressed sparse row layout

A matrix with rows of the index type `I` (`nI` rows) and columns of `J` (`nJ` columns) is stored as in
SuiteSparse's CSR: three flat arrays, the row `pointers` (`nI + 1` entries), the column `indices` and the
`values` (`nnz` entries each). The row `r` is the stored positions `pointers[r] ≤ k < pointers[r + 1]`,
and `values[k]` is the entry at the column `indices[k]`. Entries that are not stored are `0`.

## The layout and its invariant

`CsrMatrix` holds a `CompressedLayout X nI nJ` (`Tensor/Compressed.lean`), the layout that
`CscMatrix` shares with the outer index meaning the column. Its `CompressedPattern` is checked data: the
pointers are monotone from `0` to `nnz`, and in every row the indices are below `nJ` and strictly
increasing (sorted, no duplicate). There is one type `CsrMatrix X I J`; the pattern is not part of a
type, and two matrices store the same positions if `A.pattern = B.pattern`, which is decided by comparing
the arrays. `mk?` decides the invariant (`CompressedPattern.Valid`) by compiled loops, `mk` takes it
as proofs. Pointers and indices are `IndexArray`s of any storage, possibly of different widths; no
statement and no signature mentions a width.

## `A[i, j]` and `toDense`

`A[i, j]` is the stored value if `j` is stored in the row `i`, found by binary search in the row
(`CompressedLayout.get`), and `0` otherwise. Compiled code reads through `getImpl` (`@[csimp]`): the indices as
machine words (`IndexType.toUSize`), the bisection on `USize` positions over the unboxed index words, no
allocation, and the matrix only read, so a loop that indexes it does not count references to it.
`toSparseVector A` is the same matrix as a sparse vector over `I × J` (the row-major linear positions, `getElem_toSparseVector`). `toDense A : Tensor X (I × J)`
has the entries `A[i, j]` (`getElem_toDense`); compiled code runs `toDenseImpl`
(`Lemmas.toDense_eq_toDenseImpl`), the scatter of `toSparseVector A`: a
compiled expansion of the pointers and a compiled scatter, `O(nI * nJ + nnz)`, not `nI * nJ` searches
(`toDense_toSparseVector`).

## `row`

`A.row i` is the row `i` as a `SparseVector X J`: the stored indices and values of the row, copied
(`O(entries of the row)`). A `SparseVector` owns its arrays and no view type is added, since a second
sparse-vector type would be a duplicate.

## The values of a fixed pattern

`0` (the empty pattern), `c • A`, `-A` (both keep the pattern) and `addSamePattern A B h`, with
`h : A.pattern = B.pattern` (the sum of the values), act on the values only, `O(nnz)`, and have their
`toDense` theorems (`toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`).
`AddMonoidOps`, `AddGroupOps`, `LawfulModuleOps` and Mathlib's `Module` are not instances, as for
`SparseVector`: `(0 : K) • A` and `-A + A` keep explicit zeros, and two matrices are equal only if their
patterns are equal, so `toDense` of two matrices can agree where the matrices differ.

## Constructions

`ofSparseVector` reads a sparse vector over `I × J` as a matrix (`CompressedLayout.ofLinear`: the row
`v / nJ` and the column `v % nJ` of each linear position, the pointers by counting). `ofDense` stores the
entries that are not `0` (`SparseVector.ofDense`), and `ofCoo` stores the entries of a `CooTensor`
summed and sorted (`CooTensor.compress`, through `CooTensor.toSparseVector`); `toCoo` lists the stored
entries as a `CooTensor`. Their dense tensors: `toDense_ofCoo` is exact for every `X`, `toDense_ofDense`
needs a lawful `==`, and `toDense_toCoo` needs the flat laws of `X` (`0 + a = a`), because the `toDense`
of a `CooTensor` adds every entry to `0`: at `Float64`, `0.0 + -0.0 = 0.0`, so a stored `-0.0` is read
back as `0.0` and the round trips through `toCoo` are not exact there.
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
abbrev values (A : CsrMatrix X I J) : Tensor X (Fin A.pattern.nnz) := A.layout.values

/-- The number of stored entries. -/
abbrev nnz (A : CsrMatrix X I J) : Nat := A.pattern.nnz

/-- The start of every row, and `nnz` at the end. -/
abbrev pointers (A : CsrMatrix X I J) : IndexArray (nI + 1) := A.pattern.pointers

/-- The column index of every stored entry. -/
abbrev indices (A : CsrMatrix X I J) : IndexArray A.nnz := A.pattern.indices

/-- The matrix with the row pointers `pointers`, the column indices `indices` and the values `values`,
if they satisfy the invariant: pointers monotone from `0` to `nnz`, indices below `nJ` and strictly
increasing in every row. -/
def mk? {k : Nat} (pointers : IndexArray (nI + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) : Option (CsrMatrix X I J) :=
  (CompressedLayout.mk? (nInner := nJ) pointers indices values).map (⟨·⟩)

/-- The matrix of arrays that satisfy the invariant, given as a proof. -/
def ofValid {k : Nat} (pointers : IndexArray (nI + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) (h : CompressedPattern.Valid nJ pointers indices) :
    CsrMatrix X I J :=
  ⟨⟨CompressedPattern.ofValid pointers indices h, values⟩⟩

section Get

variable [Zero X]

/-- The entry at `(i, j)`: the stored value if `j` is stored in the row `i`, found by binary search in
the row, and `0` otherwise. -/
def get (A : CsrMatrix X I J) (i : I) (j : J) : X :=
  A.layout.get (toFin i) (toFin j)

/-- `A.get i j` taking its arguments borrowed: the branch of `getImpl` where the size test fails. It is the
body of `get` written out (more than one call), so that its specialisation stays a call: a specialisation
that is one call is inlined into the caller, and `CompressedLayout.get` takes the layout owned, so a caller's
loop would count references to the matrix. The index conversions `toFin` are in it, out of the caller. -/
@[noinline] def Internal.getCold (A : @& CsrMatrix X I J) (i : @& I) (j : @& J) : X :=
  Tensor.Internal.entry A.values (A.pattern.find (toFin i) (toFin j).1)

/-- The run-time body of `get` (`get_eq_getImpl`): the indices go through `IndexType.toUSize`, and the
search of the row and the value read run on machine words (`CompressedLayout.Internal.getUSize`: one match on
the storage of the pointers and one on the storage of the indices, a bisection on `USize` positions over
unboxed entries, `HasFlatRepr.uget` of the value, no allocation). The sizes are tested by `getFit`: `fitsWord`
of the storages of the values, the pointers and the indices (the constant `true` in compiled code) and one
comparison of scalars on the inner dimension `nJ`; where that test fails, the
`Nat` search of `get` (`Internal.getCold`) runs. Every argument is read, none consumed. -/
@[inline] def getImpl (A : CsrMatrix X I J) (i : I) (j : J) : X :=
  if h : CompressedLayout.Internal.getFit A.layout then
    CompressedLayout.Internal.getUSize A.layout (CompressedLayout.Internal.getFit_spec h)
      (IndexType.toUSize i)
      (IndexType.toNat_toUSize_lt i (CompressedLayout.Internal.getFit_spec h).1)
      (IndexType.toUSize j) (IndexType.toNat_toUSize_lt j (CompressedLayout.Internal.getFit_spec h).2.2.2)
  else Internal.getCold A i j

/-- Compiled code reads `A[i, j]` through `getImpl`. -/
@[csimp] theorem get_eq_getImpl : @get = @getImpl := by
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

theorem getElem_eq_get (A : CsrMatrix X I J) (i : I) (j : J) : A[(i, j)] = A.get i j := rfl

/-- The matrix as a sparse vector over `I × J`: the row-major linear positions `toFin j + nJ * toFin i`
of the stored entries, and the same values. At run time the positions are one expansion of the pointers
(`CompressedPattern.Internal.positionsCompiled`). -/
def toSparseVector (A : CsrMatrix X I J) : SparseVector X (I × J) :=
  ⟨A.pattern.toLinear, A.values⟩

theorem getElem_toSparseVector (A : CsrMatrix X I J) (i : I) (j : J) :
    A.toSparseVector[(i, j)] = A[(i, j)] :=
  (CompressedLayout.Internal.get_toFin_eq_getElem_toLinear A.layout i j).symm

/-- The dense matrix with the entries `A[i, j]` (`getElem_toDense`). Compiled code runs `toDenseImpl`
(`Lemmas.toDense_eq_toDenseImpl`): the scatter of `toSparseVector A`, one expansion of the pointers into
linear positions, then the scatter into zeros, `O(nI * nJ + nnz)` instead of `nI * nJ` searches. -/
def toDense (A : CsrMatrix X I J) : Tensor X (I × J) :=
  Tensor.ofFn fun ij => A[ij.1, ij.2]

/-- The run-time body of `toDense` (`Lemmas.toDense_eq_toDenseImpl`): the scatter of `toSparseVector A`
(`SparseVector.toDense`). It is `@[inline]` and generic in `X`, so that a caller specialises it. -/
@[inline] def toDenseImpl (A : CsrMatrix X I J) : Tensor X (I × J) :=
  SparseVector.toDense A.toSparseVector

/-! ### Proof obligations

The scatter of `toSparseVector A` has the entries `A[i, j]`. -/

/-- Compiled code runs `toDense` as `toDenseImpl`. -/
@[csimp] theorem Lemmas.toDense_eq_toDenseImpl : @toDense = @toDenseImpl := by
  funext X I J Ks K nX nI nJ _ _ _ _ _ _ A
  refine Tensor.Lemmas.ext fun ij => ?_
  obtain ⟨i, j⟩ := ij
  rw [toDense, toDenseImpl, Tensor.Lemmas.getElem_ofFn, SparseVector.Lemmas.getElem_toDense,
    getElem_toSparseVector]

/-! ### Laws of `toDense` -/

/-- The dense matrix has the entries of the sparse one. -/
@[simp] theorem getElem_toDense (A : CsrMatrix X I J) (i : I) (j : J) :
    (toDense A)[(i, j)] = A[(i, j)] :=
  Tensor.Lemmas.getElem_ofFn _ _

/-- The scatter that `toDense` runs is the dense matrix. -/
theorem toDense_toSparseVector (A : CsrMatrix X I J) :
    SparseVector.toDense A.toSparseVector = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    rw [SparseVector.Lemmas.getElem_toDense, getElem_toSparseVector, getElem_toDense]

/-- The entry of the dense matrix at a stored position `k` of the row `r` is `values[k]`. -/
theorem getElem_toDense_index (A : CsrMatrix X I J) (r : Fin nI) (k : Fin A.nnz)
    (h1 : A.pattern.start r ≤ k.1) (h2 : k.1 < A.pattern.stop r) :
    (toDense A)[((fromFin r : I), (fromFin ⟨A.indices[k], A.pattern.bounded k⟩ : J))] =
      A.values[k] := by
  rw [getElem_toDense, getElem_eq_get, get, IndexType.toFin_fromFin, IndexType.toFin_fromFin]
  exact CompressedLayout.Internal.get_eq_values A.layout r k h1 h2 (A.pattern.bounded k)

/-- A position that is stored in no row of the matrix at the column `j` holds `0`: no stored entry of
the row `i` has the column index `toFin j`. -/
theorem getElem_toDense_of_forall_ne (A : CsrMatrix X I J) (i : I) (j : J)
    (h : ∀ k : Fin A.nnz, A.pattern.start (toFin i) ≤ k.1 → k.1 < A.pattern.stop (toFin i) →
      A.indices[k] ≠ (toFin j).1) : (toDense A)[(i, j)] = 0 := by
  rw [getElem_toDense, getElem_eq_get, get]
  exact CompressedLayout.Internal.get_eq_zero A.layout _ _ h

attribute [irreducible] toDense

/-- The row `i` as a sparse vector over `J`. The row is copied: the indices of the stored entries of the
row (`IndexArray.extract`, in the storage of the matrix) and their values (`Tensor.View.extract` of the
contiguous window of the values), `O(entries of the row)`, no search. -/
def row [HasDefaultFlatRepr K Ks] (A : CsrMatrix X I J) (i : I) : SparseVector X J :=
  A.layout.segment (toFin i)

/-- The entry of the row `i` at `j` is `A[i, j]`. -/
theorem getElem_row [HasDefaultFlatRepr K Ks] (A : CsrMatrix X I J) (i : I) (j : J) :
    (A.row i : SparseVector X J)[j] = A[(i, j)] :=
  CompressedLayout.Lemmas.getElem_segment A.layout (toFin i) j

/-- The dense vector of the row `i` is the row `i` of the dense matrix. -/
theorem getElem_toDense_row [HasDefaultFlatRepr K Ks] (A : CsrMatrix X I J) (i : I) (j : J) :
    (SparseVector.toDense (A.row i : SparseVector X J))[j] = (toDense A)[(i, j)] := by
  rw [SparseVector.Lemmas.getElem_toDense, getElem_row, getElem_toDense]

/-- The matrix of a sparse vector over `I × J`: the linear position `v` of an entry is the column
`v % nJ` of the row `v / nJ`. The pattern is that of `v` (`toLinear_ofSparseVector`) and the values are
those of `v`. At run time the pointers are one counting pass and the indices one pass of `IndexArray.map`
(`Tensor.countOffsets`). -/
def ofSparseVector (v : SparseVector X (I × J)) : CsrMatrix X I J :=
  ⟨CompressedLayout.ofLinear v.pattern v.values⟩

/-- The entry of the matrix of a sparse vector at `(i, j)` is the entry of the vector. -/
theorem getElem_ofSparseVector (v : SparseVector X (I × J)) (i : I) (j : J) :
    (ofSparseVector v)[(i, j)] = v[(i, j)] :=
  CompressedLayout.Internal.get_toFin_ofLinear v.pattern v.values i j

omit [Zero X] in
/-- The linear pattern of the matrix of a sparse vector is the pattern of the vector. -/
theorem toLinear_ofSparseVector (v : SparseVector X (I × J)) :
    (ofSparseVector v).pattern.toLinear = v.pattern :=
  CompressedPattern.Lemmas.toLinear_ofLinear v.pattern

/-- The dense matrix of the matrix of a sparse vector is the dense tensor of the vector. -/
theorem toDense_ofSparseVector (v : SparseVector X (I × J)) :
    toDense (ofSparseVector v) = SparseVector.toDense v :=
  Tensor.Lemmas.ext fun ij => by
    rw [SparseVector.Lemmas.getElem_toDense, getElem_toDense (ofSparseVector v) ij.1 ij.2,
      getElem_ofSparseVector]

/-- The matrix of the entries of `x` that are not `0` (`!(x[i, j] == 0)`), by row, and in each row by
column: `ofSparseVector (SparseVector.ofDense x)`. For `Float64` the entries `-0.0` are dropped and `NaN`
is kept, as in `SparseVector.ofDense`. -/
def ofDense [BEq X] (x : Tensor X (I × J)) : CsrMatrix X I J :=
  ofSparseVector (SparseVector.ofDense x)

/-- Storing the entries of `x` that are not `0` and reading them back gives `x`, when `==` is lawful. -/
theorem toDense_ofDense [BEq X] [LawfulBEq X] (x : Tensor X (I × J)) : toDense (ofDense x) = x :=
  (toDense_ofSparseVector _).trans (SparseVector.Lemmas.toDense_ofDense x)

/-- The matrix of a COO tensor over `I × J`: the entries are summed and sorted by position
(`CooTensor.compress`), then read as a matrix, `ofSparseVector x.toSparseVector`. The stored positions
are those that have an entry, whatever its sum is. -/
def ofCoo [Add X] (x : CooTensor X (I × J)) : CsrMatrix X I J :=
  ofSparseVector x.toSparseVector

/-- The dense matrix of `ofCoo x` is the dense tensor of `x`, with the sum of the entries at each
position in stored order from `0`: exact, for every `X`. -/
theorem toDense_ofCoo [Add X] (x : CooTensor X (I × J)) : toDense (ofCoo x) = CooTensor.toDense x :=
  (toDense_ofSparseVector _).trans (CooTensor.Lemmas.toDense_toSparseVector x)

/-- The stored entries as a COO tensor over `I × J`: the entry `k` is `values[k]` at the row-major
linear position of `toLinear`. -/
def toCoo (A : CsrMatrix X I J) : CooTensor X (I × J) :=
  ⟨A.nnz, A.pattern.toLinear.indices, A.pattern.toLinear.bounded, A.values⟩

end Get

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

/-- The matrix with no stored entry. -/
instance : Zero (CsrMatrix X I J) := ⟨⟨0⟩⟩

/-- `c • A` has the pattern of `A` and the values `c • A.values`. -/
instance : SMul K (CsrMatrix X I J) := ⟨fun c A => ⟨c • A.layout⟩⟩

/-- `-A` has the pattern of `A` and the values `-A.values`. -/
instance : Neg (CsrMatrix X I J) := ⟨fun A => ⟨-A.layout⟩⟩

/-- The sum of two matrices with the same pattern: the pattern of `A` and the sum of the values. -/
def addSamePattern (A B : CsrMatrix X I J) (h : A.pattern = B.pattern) : CsrMatrix X I J :=
  ⟨A.layout.addSamePattern B.layout h⟩

omit [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] in
theorem toDense_zero [Zero X] [Zero K] [HasFlatRepr.LawfulZero X Ks] :
    toDense (0 : CsrMatrix X I J) = 0 :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_zero]
    exact CompressedLayout.Lemmas.get_zero (toFin i) (toFin j)

variable [Zero X] [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem toDense_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (c : K) (A : CsrMatrix X I J) :
    toDense (c • A) = c • toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_smul, getElem_toDense]
    exact CompressedLayout.Lemmas.get_smul c A.layout (toFin i) (toFin j)

theorem toDense_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (A : CsrMatrix X I J) :
    toDense (-A) = -toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_neg, getElem_toDense]
    exact CompressedLayout.Lemmas.get_neg A.layout (toFin i) (toFin j)

theorem toDense_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (A B : CsrMatrix X I J)
    (h : A.pattern = B.pattern) : toDense (A.addSamePattern B h) = toDense A + toDense B :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense]
    exact CompressedLayout.Lemmas.get_addSamePattern A.layout B.layout h (toFin i) (toFin j)

end Ops

section Lawful

variable [Zero X] [Add X] [RingOps K] [LawfulRingOps K] [HasFlatRepr.LawfulZero X Ks]
  [HasFlatRepr.LawfulAdd X Ks]

/-- The dense tensor of `toCoo A` is the dense matrix of `A`. The `toDense` of a COO tensor adds each
entry to `0`, so this needs `0 + a = a`, given by the flat laws; at `Float64` a stored `-0.0` reads back
as `0.0 + -0.0 = 0.0`, which is why it holds there only for the laws and not bit for bit. -/
theorem toDense_toCoo (A : CsrMatrix X I J) : CooTensor.toDense A.toCoo = toDense A :=
  (CooTensor.Internal.toDense_ofSparseVector A.toSparseVector).trans (toDense_toSparseVector A)

end Lawful

end CsrMatrix

end NumLean
