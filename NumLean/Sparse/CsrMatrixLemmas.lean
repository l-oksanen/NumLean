module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CooTensorLemmas

/-!
# `CsrMatrix`: lemmas

The laws of `Sparse/CsrMatrix.lean`, in namespace `CsrMatrix.Lemmas`:

* `mk?` accepts exactly the tables of checked pointers and indices that are increasing in every row (`mk?_eq_some`,
  `mk?_eq_none`, `mk?_isSome_iff`),
  and the number of stored entries (`nnz_ofValid`, `nnz_le`, `nnz_toCoo`, …).
* The entry `A[i, j]` and the dense matrix: `getElem_toDense`, `getElem_toDense_index`,
  `getElem_toDense_of_forall_ne`; `toDense` is the scatter of `toSparseVector` (`toDense_toSparseVector`).
* `row` (`getElem_row`, `getElem_toDense_row`), `ofSparseVector`, `ofDense`, `ofCoo` and `toCoo`
  (`toDense_ofSparseVector`, `toDense_ofDense`, `toDense_ofCoo`, `toDense_toCoo`).
* The values of a fixed pattern (`toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`).
-/

@[expose] public section

namespace NumLean

namespace CsrMatrix.Lemmas

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] {k : Nat}

/-- Checked pointers and indices that are increasing in every row make a matrix: `mk?` of their tables. -/
theorem mk?_eq_some (pointers : Tensor.Offsets nI k) (indices : Tensor.LookupMap k nJ)
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    (mk? pointers.table indices.table values : Option (CsrMatrix X I J)) =
      some (ofValid pointers indices values h) := by
  simp [mk?, CompressedLayout.Lemmas.mk?_eq_some pointers indices values h, ofValid]

/-- Arrays that are not the tables of checked pointers and indices that are increasing in every row make no
matrix. -/
theorem mk?_eq_none (pointers : IndexArray (nI + 1)) (indices : IndexArray k)
    (values : X^[k])
    (h : ∀ (p : Tensor.Offsets nI k) (i : Tensor.LookupMap k nJ), p.table = pointers →
      i.table = indices → ¬ CompressedPattern.SortedSegments p i) :
    (mk? pointers indices values : Option (CsrMatrix X I J)) = none := by
  simp [mk?, CompressedLayout.Lemmas.mk?_eq_none pointers indices values h]

theorem mk?_isSome_iff (pointers : IndexArray (nI + 1)) (indices : IndexArray k)
    (values : X^[k]) :
    (mk? pointers indices values : Option (CsrMatrix X I J)).isSome ↔
      ∃ (p : Tensor.Offsets nI k) (i : Tensor.LookupMap k nJ), p.table = pointers ∧ i.table = indices ∧
        CompressedPattern.SortedSegments p i := by
  constructor
  · intro h
    by_contra hne
    rw [mk?_eq_none pointers indices values fun p i hp hi hs => hne ⟨p, i, hp, hi, hs⟩] at h
    exact absurd h (by simp)
  · rintro ⟨p, i, rfl, rfl, hs⟩
    simp [mk?_eq_some p i values hs]

@[simp] theorem nnz_ofValid (pointers : Tensor.Offsets nI k) (indices : Tensor.LookupMap k nJ)
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    (ofValid pointers indices values h : CsrMatrix X I J).nnz = k := rfl

/-- A matrix built by `mk?` has as many stored entries as the arrays. -/
theorem nnz_of_mk?_eq_some {pointers : IndexArray (nI + 1)} {indices : IndexArray k}
    {values : X^[k]} {A : CsrMatrix X I J} (h : mk? pointers indices values = some A) :
    A.nnz = k := by
  have hsome : (mk? pointers indices values : Option (CsrMatrix X I J)).isSome := by rw [h]; rfl
  obtain ⟨p, i, rfl, rfl, hs⟩ := (mk?_isSome_iff pointers indices values).1 hsome
  rw [mk?_eq_some p i values hs] at h
  cases h
  rfl

/-- The last row pointer is the number of stored entries. -/
theorem getElem_pointers_last (A : CsrMatrix X I J) : A.pointers.table[nI] = A.nnz :=
  A.pointers.getElem_last

/-- The number of stored entries is at most `nI * nJ`: the positions are distinct and below it. -/
theorem nnz_le (A : CsrMatrix X I J) : A.nnz ≤ nI * nJ := by
  have h := A.toSparseVector.pattern.sorted
  have hb := A.toSparseVector.pattern.indices.bounded
  have hinj := IndexArray.Lemmas.Sorted.injective h
  have := Fintype.card_le_of_injective (fun k : Fin A.nnz => (⟨_, hb k⟩ : Fin (nI * nJ))) fun a b e =>
    hinj (congrArg Fin.val e)
  simpa using this

/-! ### The entry and the dense matrix -/

section Get

variable [Zero X]

theorem getElem_eq_get (A : CsrMatrix X I J) (i : I) (j : J) : A[i, j] = A.get i j := rfl

/-- The matrix as a sparse vector has the entries of the matrix. -/
theorem getElem_toSparseVector (A : CsrMatrix X I J) (i : I) (j : J) :
    A.toSparseVector[i, j] = A[i, j] :=
  (CompressedLayout.Internal.get_toFin_eq_getElem_toLinear A.layout i j).symm

/-- The dense matrix has the entries of the sparse one. -/
@[simp] theorem getElem_toDense (A : CsrMatrix X I J) (i : I) (j : J) :
    (toDense A)[i, j] = A[i, j] := by
  rw [toDense]
  exact Tensor.Lemmas.getElem_ofFn _ _

/-- The scatter that `toDense` runs is the dense matrix. -/
theorem toDense_toSparseVector (A : CsrMatrix X I J) :
    SparseVector.toDense A.toSparseVector = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [SparseVector.Lemmas.getElem_toDense, getElem_toSparseVector, getElem_toDense]

/-- The entry of the dense matrix at a stored position `k` of the row `r` is `values[k]`. -/
theorem getElem_toDense_index (A : CsrMatrix X I J) (r : Fin nI) (k : Fin A.nnz)
    (h1 : A.pointers.start r ≤ k.1) (h2 : k.1 < A.pointers.finish r) :
    (toDense A)[(fromFin r : I), (fromFin (A.indices.get k) : J)] = A.values[k] := by
  rw [getElem_toDense, getElem_eq_get, get, IndexType.toFin_fromFin, IndexType.toFin_fromFin]
  exact CompressedLayout.Internal.get_eq_values A.layout r k h1 h2 (A.indices.bounded k)

/-- A position that is stored in no row of the matrix at the column `j` holds `0`: no stored entry of
the row `i` has the column index `toFin j`. -/
theorem getElem_toDense_of_forall_ne (A : CsrMatrix X I J) (i : I) (j : J)
    (h : ∀ k : Fin A.nnz, A.pointers.start (toFin i) ≤ k.1 → k.1 < A.pointers.finish (toFin i) →
      A.indices.table[k] ≠ (toFin j).1) : (toDense A)[i, j] = 0 := by
  rw [getElem_toDense, getElem_eq_get, get]
  exact CompressedLayout.Internal.get_eq_zero A.layout _ _ h

/-! ### Rows -/

/-- The entry of the row `i` at `j` is `A[i, j]`. -/
theorem getElem_row [HasDefaultFlatRepr K Ks] (A : CsrMatrix X I J) (i : I) (j : J) :
    (A.row i : SparseVector X J)[j] = A[i, j] :=
  CompressedLayout.Lemmas.getElem_segment A.layout (toFin i) j

/-- The dense vector of the row `i` is the row `i` of the dense matrix. -/
theorem getElem_toDense_row [HasDefaultFlatRepr K Ks] (A : CsrMatrix X I J) (i : I) (j : J) :
    (SparseVector.toDense (A.row i : SparseVector X J))[j] = (toDense A)[i, j] := by
  rw [SparseVector.Lemmas.getElem_toDense, getElem_row, getElem_toDense]

/-! ### Constructions -/

/-- The entry of the matrix of a sparse vector at `(i, j)` is the entry of the vector. -/
theorem getElem_ofSparseVector (v : SparseVector X (I × J)) (i : I) (j : J) :
    (ofSparseVector v)[i, j] = v[i, j] :=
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
    obtain ⟨i, j⟩ := ij
    rw [SparseVector.Lemmas.getElem_toDense, getElem_toDense (ofSparseVector v) i j,
      getElem_ofSparseVector]

/-- Storing the entries of `x` that are not `0` and reading them back gives `x`, when `==` is lawful. -/
theorem toDense_ofDense [BEq X] [LawfulBEq X] (x : X^[I, J]) : toDense (ofDense x) = x :=
  (toDense_ofSparseVector _).trans (SparseVector.Lemmas.toDense_ofDense x)

/-- The dense matrix of `ofCoo x` is the dense tensor of `x`, with the sum of the entries at each
position in stored order from `0`: exact, for every `X`. -/
theorem toDense_ofCoo [Add X] (x : CooTensor X (I × J)) : toDense (ofCoo x) = CooTensor.toDense x :=
  (toDense_ofSparseVector _).trans (CooTensor.Lemmas.toDense_toSparseVector x)

end Get

/-! ### The values of a fixed pattern -/

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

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

/-! ### Foreign code -/

theorem size_valuesData (A : CsrMatrix X I J) : ArrayType.size A.valuesData = A.nnz * nX :=
  A.values.size_data

section Construct

variable [Zero X]

omit [Zero X] in
@[simp] theorem nnz_ofSparseVector (v : SparseVector X (I × J)) : (ofSparseVector v).nnz = v.nnz :=
  rfl

@[simp] theorem nnz_ofDense [BEq X] (x : X^[I, J]) :
    (ofDense x : CsrMatrix X I J).nnz = (SparseVector.ofDense x).nnz := rfl

/-- The number of stored entries of `ofCoo x` is the number of distinct positions of `x`. -/
@[simp] theorem nnz_ofCoo [Add X] (x : CooTensor X (I × J)) :
    (ofCoo x : CsrMatrix X I J).nnz = (CooTensor.compress x).nnz := rfl

omit [Zero X] in
@[simp] theorem nnz_toCoo (A : CsrMatrix X I J) : A.toCoo.nnz = A.nnz := rfl

omit [Zero X] in
/-- The entries of `toCoo A` are the values of `A`. -/
@[simp] theorem values_toCoo (A : CsrMatrix X I J) : A.toCoo.values = A.values := rfl

omit [Zero X] in
/-- The positions of `toCoo A` are the row-major linear positions of the stored entries. -/
theorem getElem_indices_toCoo (A : CsrMatrix X I J) (k : Fin A.nnz) :
    A.toCoo.indices.table[k.1]'k.2 = A.indices.table[k] + nJ * (A.pointers.segmentOf k).1 :=
  CompressedPattern.Lemmas.getElem_toLinear A.pattern k

end Construct

section OfCoo

variable [AddCommMonoid X]

/-- The entry of `ofCoo x` is the sum of the values of the triples at that position. -/
theorem getElem_ofCoo (x : CooTensor X (I × J)) (i : I) (j : J) :
    (ofCoo x : CsrMatrix X I J)[i, j] = ∑ k : Fin x.nnz with x.indices.table[k] = (toFin (i, j)).1, x.values[k] := by
  rw [← getElem_toDense, toDense_ofCoo, CooTensor.Lemmas.getElem_toDense_eq_sum]

end OfCoo

/-! ### `toCoo` -/

section ToCoo

variable [Zero X] [Add X] [RingOps K] [LawfulRingOps K] [HasFlatRepr.LawfulZero X Ks]
  [HasFlatRepr.LawfulAdd X Ks]

/-- The dense tensor of `toCoo A` is the dense matrix of `A`. The `toDense` of a COO tensor adds each entry
to `0`, so this needs `0 + a = a`, given by the flat laws. It is not exact bit for bit at `Float64`: a stored
`-0.0` is read back as `0.0 + -0.0 = 0.0`, so the round trips through `toCoo` are exact only up to the laws. -/
theorem toDense_toCoo (A : CsrMatrix X I J) : CooTensor.toDense A.toCoo = toDense A :=
  (CooTensor.Internal.toDense_ofSparseVector A.toSparseVector).trans (toDense_toSparseVector A)

end ToCoo

end CsrMatrix.Lemmas

end NumLean
