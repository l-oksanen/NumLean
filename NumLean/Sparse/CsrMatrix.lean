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
public import NumLean.Sparse.SparseVector
public import NumLean.Sparse.Internal.Compressed.Pattern
public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.Internal.CsrMatrix.ToDense
public import NumLean.Sparse.Internal.CsrMatrix.Construct
public import NumLean.Sparse.Internal.Compressed.Segment
public import NumLean.Sparse.Internal.Compressed.Algebra

/-!
# `CsrMatrix X I J`: a matrix in compressed sparse row layout

A matrix with rows of the index type `I` (`nI` rows) and columns of `J` (`nJ` columns) is stored as in
SuiteSparse's CSR: three flat arrays, the row `pointers` (`nI + 1` entries), the column `indices` and the
`values` (`nnz` entries each). The row `r` is the stored positions `pointers[r] ≤ k < pointers[r + 1]`,
and `values[k]` is the entry at the column `indices[k]`. Entries that are not stored are `0`.

## The layout and its invariant

`CsrMatrix` holds a `CompressedLayout X nI nJ` (`Internal/Compressed/Pattern.lean`), the layout that
`CscMatrix` shares with the outer index meaning the column. Its `CompressedPattern` is checked data: the
pointers are monotone from `0` to `nnz`, and in every row the indices are below `nJ` and strictly
increasing (sorted, no duplicate). There is one type `CsrMatrix X I J`; the pattern is not part of a
type, and two matrices store the same positions if `A.pattern = B.pattern`, which is decided by comparing
the arrays. `mk?` decides the invariant (`CompressedPattern.Valid`) by compiled loops, `mk` takes it
as proofs. Pointers and indices are `IndexArray`s of any storage, possibly of different widths; no
statement and no signature mentions a width.

## `A[i, j]` and `toDense`

`A[i, j]` is the stored value if `j` is stored in the row `i`, found by binary search in the row
(`CompressedLayout.get`), and `0` otherwise. `toSparseVector A` is the same matrix as a sparse vector
over `I × J` (the row-major linear positions, `getElem_toSparseVector`). `toDense A : Tensor X (I × J)`
has the entries `A[i, j]` (`getElem_toDense`); it is the scatter of `toSparseVector A`, a
compiled expansion of the pointers and a compiled scatter, `O(nI * nJ + nnz)`, not `nI * nJ` searches
(`toDense_toSparseVector`).

## `row`

`A.row i` is the row `i` as a `SparseVector X J`: the stored indices and values of the row, copied
(`O(entries of the row)`). A `SparseVector` owns its arrays and no view type is added, since a second
sparse-vector type would go against decision 1 of the plan (`ai/notes/sparse_first_pass_plan.md`).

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

instance : GetElem (CsrMatrix X I J) (I × J) X (fun _ _ => True) where
  getElem A ij _ := A.get ij.1 ij.2

theorem getElem_eq_get (A : CsrMatrix X I J) (i : I) (j : J) : A[(i, j)] = A.get i j := rfl

/-- The matrix as a sparse vector over `I × J`: the row-major linear positions `toFin j + nJ * toFin i`
of the stored entries, and the same values. At run time the positions are one expansion of the pointers
(`CompressedPattern.positions`). -/
def toSparseVector (A : CsrMatrix X I J) : SparseVector X (I × J) :=
  ⟨A.pattern.toLinear, A.values⟩

theorem getElem_toSparseVector (A : CsrMatrix X I J) (i : I) (j : J) :
    A.toSparseVector[(i, j)] = A[(i, j)] :=
  (CompressedLayout.Internal.get_toFin_eq_getElem_toLinear A.layout i j).symm

/-- The dense matrix with the entries `A[i, j]`: the scatter of `toSparseVector A`, one expansion of the
pointers into linear positions, then the scatter into zeros, `O(nI * nJ + nnz)` instead of `nI * nJ`
searches. -/
@[inline] def toDense (A : CsrMatrix X I J) : Tensor X (I × J) :=
  SparseVector.toDense A.toSparseVector

/-- The dense matrix has the entries of the sparse one. -/
@[simp] theorem getElem_toDense (A : CsrMatrix X I J) (i : I) (j : J) :
    (toDense A)[(i, j)] = A[(i, j)] := by
  rw [toDense, SparseVector.getElem_toDense, getElem_toSparseVector]

/-- The scatter that `toDense` runs is the dense matrix. -/
theorem toDense_toSparseVector (A : CsrMatrix X I J) :
    SparseVector.toDense A.toSparseVector = toDense A :=
  rfl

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
  CompressedLayout.getElem_segment A.layout (toFin i) j

/-- The dense vector of the row `i` is the row `i` of the dense matrix. -/
theorem getElem_toDense_row [HasDefaultFlatRepr K Ks] (A : CsrMatrix X I J) (i : I) (j : J) :
    (SparseVector.toDense (A.row i : SparseVector X J))[j] = (toDense A)[(i, j)] := by
  rw [SparseVector.getElem_toDense, getElem_row, getElem_toDense]

/-- The matrix of a sparse vector over `I × J`: the linear position `v` of an entry is the column
`v % nJ` of the row `v / nJ`. The pattern is that of `v` (`toLinear_ofSparseVector`) and the values are
those of `v`. At run time the pointers are one counting pass and the indices one pass of `IndexArray.map`
(`CompressedPattern.countPointers`). -/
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
  CompressedPattern.toLinear_ofLinear v.pattern

/-- The dense matrix of the matrix of a sparse vector is the dense tensor of the vector. -/
theorem toDense_ofSparseVector (v : SparseVector X (I × J)) :
    toDense (ofSparseVector v) = SparseVector.toDense v :=
  Tensor.ext fun ij => by
    rw [SparseVector.getElem_toDense, getElem_toDense (ofSparseVector v) ij.1 ij.2,
      getElem_ofSparseVector]

/-- The matrix of the entries of `x` that are not `0` (`!(x[i, j] == 0)`), by row, and in each row by
column: `ofSparseVector (SparseVector.ofDense x)`. For `Float64` the entries `-0.0` are dropped and `NaN`
is kept, as in `SparseVector.ofDense`. -/
def ofDense [BEq X] (x : Tensor X (I × J)) : CsrMatrix X I J :=
  ofSparseVector (SparseVector.ofDense x)

/-- Storing the entries of `x` that are not `0` and reading them back gives `x`, when `==` is lawful. -/
theorem toDense_ofDense [BEq X] [LawfulBEq X] (x : Tensor X (I × J)) : toDense (ofDense x) = x :=
  (toDense_ofSparseVector _).trans (SparseVector.toDense_ofDense x)

/-- The matrix of a COO tensor over `I × J`: the entries are summed and sorted by position
(`CooTensor.compress`), then read as a matrix, `ofSparseVector x.toSparseVector`. The stored positions
are those that have an entry, whatever its sum is. -/
def ofCoo [Add X] (x : CooTensor X (I × J)) : CsrMatrix X I J :=
  ofSparseVector x.toSparseVector

/-- The dense matrix of `ofCoo x` is the dense tensor of `x`, with the sum of the entries at each
position in stored order from `0`: exact, for every `X`. -/
theorem toDense_ofCoo [Add X] (x : CooTensor X (I × J)) : toDense (ofCoo x) = CooTensor.toDense x :=
  (toDense_ofSparseVector _).trans (CooTensor.toDense_toSparseVector x)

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
  Tensor.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.getElem_zero]
    exact CompressedLayout.get_zero (toFin i) (toFin j)

variable [Zero X] [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem toDense_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (c : K) (A : CsrMatrix X I J) :
    toDense (c • A) = c • toDense A :=
  Tensor.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.getElem_smul, getElem_toDense]
    exact CompressedLayout.get_smul c A.layout (toFin i) (toFin j)

theorem toDense_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (A : CsrMatrix X I J) :
    toDense (-A) = -toDense A :=
  Tensor.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.getElem_neg, getElem_toDense]
    exact CompressedLayout.get_neg A.layout (toFin i) (toFin j)

theorem toDense_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (A B : CsrMatrix X I J)
    (h : A.pattern = B.pattern) : toDense (A.addSamePattern B h) = toDense A + toDense B :=
  Tensor.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, Tensor.getElem_add, getElem_toDense, getElem_toDense]
    exact CompressedLayout.get_addSamePattern A.layout B.layout h (toFin i) (toFin j)

end Ops

section Lawful

variable [Zero X] [Add X] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]
  [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]
  [HasFlatRepr.LawfulAdd X Ks]

/-- The dense tensor of `toCoo A` is the dense matrix of `A`. The `toDense` of a COO tensor adds each
entry to `0`, so this needs `0 + a = a`, given by the flat laws; at `Float64` a stored `-0.0` reads back
as `0.0 + -0.0 = 0.0`, which is why it holds there only for the laws and not bit for bit. -/
theorem toDense_toCoo (A : CsrMatrix X I J) : CooTensor.toDense A.toCoo = toDense A :=
  (CooTensor.Internal.toDense_ofSparseVector A.toSparseVector).trans (toDense_toSparseVector A)

end Lawful

end CsrMatrix

end NumLean
