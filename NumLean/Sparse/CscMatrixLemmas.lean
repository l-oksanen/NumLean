module

public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.CsrMatrixLemmas

/-!
# `CscMatrix`: lemmas

The laws of `Sparse/CscMatrix.lean`, in namespace `CscMatrix.Lemmas`:

* `mk?` accepts exactly the tables of checked pointers and indices that are increasing in every column
  (`mk?_eq_some`, `mk?_eq_none`, `mk?_isSome_iff`),
  and the number of stored entries (`nnz_ofValid`, `nnz_le`, `nnz_toCoo`, …).
* The entry `A[i, j]` and the dense matrix: `getElem_toDense`, `getElem_toDense_index`,
  `getElem_toDense_of_forall_ne`; `col` (`getElem_col`, `getElem_toDense_col`).
* `ofCoo` and `toCoo` (`toDense_ofCoo`, `toDense_toCoo` in `OperationsLemmas.lean`).
* The values of a fixed pattern (`toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`).

The conversions to and from CSR (`getElem_toCsr`, `getElem_toCsc`, `nnz_transpose`, …) are in
`Sparse/OperationsLemmas.lean`.
-/

@[expose] public section

namespace NumLean

namespace CscMatrix.Lemmas

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] {k : Nat}

/-- Checked pointers and indices that are increasing in every column make a matrix: `mk?` of their tables. -/
theorem mk?_eq_some (pointers : Tensor.Offsets nJ k) (indices : Tensor.LookupMap k nI)
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    (mk? pointers.table indices.table values : Option (CscMatrix X I J)) =
      some (ofValid pointers indices values h) := by
  simp [mk?, CompressedLayout.Lemmas.mk?_eq_some pointers indices values h, ofValid]

/-- Arrays that are not the tables of checked pointers and indices that are increasing in every column make no
matrix. -/
theorem mk?_eq_none (pointers : IndexArray (nJ + 1)) (indices : IndexArray k)
    (values : X^[k])
    (h : ∀ (p : Tensor.Offsets nJ k) (i : Tensor.LookupMap k nI), p.table = pointers →
      i.table = indices → ¬ CompressedPattern.SortedSegments p i) :
    (mk? pointers indices values : Option (CscMatrix X I J)) = none := by
  simp [mk?, CompressedLayout.Lemmas.mk?_eq_none pointers indices values h]

theorem mk?_isSome_iff (pointers : IndexArray (nJ + 1)) (indices : IndexArray k)
    (values : X^[k]) :
    (mk? pointers indices values : Option (CscMatrix X I J)).isSome ↔
      ∃ (p : Tensor.Offsets nJ k) (i : Tensor.LookupMap k nI), p.table = pointers ∧ i.table = indices ∧
        CompressedPattern.SortedSegments p i := by
  constructor
  · intro h
    by_contra hne
    rw [mk?_eq_none pointers indices values fun p i hp hi hs => hne ⟨p, i, hp, hi, hs⟩] at h
    exact absurd h (by simp)
  · rintro ⟨p, i, rfl, rfl, hs⟩
    simp [mk?_eq_some p i values hs]

@[simp] theorem nnz_ofValid (pointers : Tensor.Offsets nJ k) (indices : Tensor.LookupMap k nI)
    (values : X^[k]) (h : CompressedPattern.SortedSegments pointers indices) :
    (ofValid pointers indices values h : CscMatrix X I J).nnz = k := rfl

/-- A matrix built by `mk?` has as many stored entries as the arrays. -/
theorem nnz_of_mk?_eq_some {pointers : IndexArray (nJ + 1)} {indices : IndexArray k}
    {values : X^[k]} {A : CscMatrix X I J} (h : mk? pointers indices values = some A) :
    A.nnz = k := by
  have hsome : (mk? pointers indices values : Option (CscMatrix X I J)).isSome := by rw [h]; rfl
  obtain ⟨p, i, rfl, rfl, hs⟩ := (mk?_isSome_iff pointers indices values).1 hsome
  rw [mk?_eq_some p i values hs] at h
  cases h
  rfl

/-- The last column pointer is the number of stored entries. -/
theorem getElem_pointers_last (A : CscMatrix X I J) : A.pointers.table[nJ] = A.nnz :=
  A.pointers.getElem_last

/-- The number of stored entries is at most `nI * nJ`. -/
theorem nnz_le (A : CscMatrix X I J) : A.nnz ≤ nI * nJ := by
  have h := A.layout.pattern.toLinear.sorted
  have hb := A.layout.pattern.toLinear.indices.bounded
  have hinj := IndexArray.Lemmas.Sorted.injective h
  have := Fintype.card_le_of_injective
    (fun k : Fin A.nnz => (⟨_, hb k⟩ : Fin (nJ * nI))) fun a b e => hinj (congrArg Fin.val e)
  simpa [Nat.mul_comm] using this

/-! ### The entry and the dense matrix -/

section Get

variable [Zero X]

theorem getElem_eq_get (A : CscMatrix X I J) (i : I) (j : J) : A[i, j] = A.get i j := rfl

/-- The dense matrix has the entries of the sparse one. -/
@[simp] theorem getElem_toDense (A : CscMatrix X I J) (i : I) (j : J) :
    (toDense A)[i, j] = A[i, j] := by
  rw [toDense]
  exact Tensor.Lemmas.getElem_ofFn _ _

/-- The entry of the dense matrix at a stored position `k` of the column `c` is `values[k]`. -/
theorem getElem_toDense_index (A : CscMatrix X I J) (c : Fin nJ) (k : Fin A.nnz)
    (h1 : A.pointers.start c ≤ k.1) (h2 : k.1 < A.pointers.finish c) :
    (toDense A)[(fromFin (A.indices.get k) : I), (fromFin c : J)] =
      A.values[k] := by
  rw [getElem_toDense, getElem_eq_get, get, IndexType.toFin_fromFin, IndexType.toFin_fromFin]
  exact CompressedLayout.Internal.get_eq_values A.layout c k h1 h2 (A.indices.bounded k)

/-- A position with no stored entry in its column holds `0`: no stored entry of the column `toFin j` has
the row index `toFin i`. -/
theorem getElem_toDense_of_forall_ne (A : CscMatrix X I J) (i : I) (j : J)
    (h : ∀ k : Fin A.nnz, A.pointers.start (toFin j) ≤ k.1 → k.1 < A.pointers.finish (toFin j) →
      A.indices.table[k] ≠ (toFin i).1) : (toDense A)[i, j] = 0 := by
  rw [getElem_toDense, getElem_eq_get, get]
  exact CompressedLayout.Internal.get_eq_zero A.layout _ _ h

/-! ### Columns -/

/-- The entry of the column `j` at `i` is `A[i, j]`. -/
theorem getElem_col [HasDefaultFlatRepr K Ks] (A : CscMatrix X I J) (i : I) (j : J) :
    (A.col j : SparseVector X I)[i] = A[i, j] :=
  CompressedLayout.Lemmas.getElem_segment A.layout (toFin j) i

/-- The dense vector of the column `j` is the column `j` of the dense matrix. -/
theorem getElem_toDense_col [HasDefaultFlatRepr K Ks] (A : CscMatrix X I J) (i : I) (j : J) :
    (SparseVector.toDense (A.col j : SparseVector X I))[i] = (toDense A)[i, j] := by
  rw [SparseVector.Lemmas.getElem_toDense, getElem_col, getElem_toDense]

/-! ### From COO -/

/-- The dense matrix of `ofCoo x` is the dense tensor of `x`, with the sum of the entries at each
position in stored order from `0`: exact, for every `X`. -/
theorem toDense_ofCoo [Add X] (x : CooTensor X (I × J)) : toDense (ofCoo x) = CooTensor.toDense x :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    calc (toDense (ofCoo x))[i, j] =
          (CsrMatrix.toDense (CsrMatrix.ofCoo x.transpose))[j, i] := by
            rw [getElem_toDense, CsrMatrix.Lemmas.getElem_toDense]; rfl
      _ = (CooTensor.toDense x.transpose)[(j, i)] := by rw [CsrMatrix.Lemmas.toDense_ofCoo]
      _ = (CooTensor.toDense x)[i, j] := CooTensor.Lemmas.getElem_toDense_transpose x j i

end Get

/-! ### The values of a fixed pattern -/

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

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

/-! ### Foreign code -/

theorem size_valuesData (A : CscMatrix X I J) : ArrayType.size A.valuesData = A.nnz * nX :=
  A.values.size_data

section Construct

variable [Zero X]

/-- The number of stored entries of `ofCoo x` is the number of distinct positions of `x`. -/
@[simp] theorem nnz_ofCoo [Add X] (x : CooTensor X (I × J)) :
    (ofCoo x : CscMatrix X I J).nnz = (CooTensor.compress x.transpose).nnz :=
  rfl

omit [Zero X] in
@[simp] theorem nnz_toCoo (A : CscMatrix X I J) : A.toCoo.nnz = A.nnz := rfl

omit [Zero X] in
/-- The entries of `toCoo A` are the values of `A`. -/
@[simp] theorem values_toCoo (A : CscMatrix X I J) : A.toCoo.values = A.values := rfl

end Construct

section OfCoo

variable [AddCommMonoid X]

/-- The entry of `ofCoo x` is the sum of the values of the triples at that position. -/
theorem getElem_ofCoo (x : CooTensor X (I × J)) (i : I) (j : J) :
    (ofCoo x : CscMatrix X I J)[i, j] = ∑ k : Fin x.nnz with x.indices.table[k] = (toFin (i, j)).1, x.values[k] := by
  rw [← getElem_toDense, toDense_ofCoo, CooTensor.Lemmas.getElem_toDense_eq_sum]

end OfCoo

end CscMatrix.Lemmas

end NumLean
