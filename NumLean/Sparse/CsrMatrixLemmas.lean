module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CooTensorLemmas

/-!
# `CsrMatrix`: lemmas

`mk?` accepts exactly the arrays that satisfy the invariant (`mk?_eq_some`, `mk?_eq_none`,
`mk?_isSome_iff`), and the facts on the number of stored entries.
-/

@[expose] public section

namespace NumLean

namespace CsrMatrix

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] {k : Nat}

/-- Arrays that satisfy the invariant make a matrix. -/
theorem mk?_eq_some (pointers : IndexArray (nI + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) (h : CompressedPattern.Valid nJ pointers indices) :
    (mk? pointers indices values : Option (CsrMatrix X I J)) =
      some (ofValid pointers indices values h) := by
  simp [mk?, CompressedLayout.mk?, h, ofValid]

/-- Arrays that do not satisfy the invariant make no matrix. -/
theorem mk?_eq_none (pointers : IndexArray (nI + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) (h : ¬ CompressedPattern.Valid nJ pointers indices) :
    (mk? pointers indices values : Option (CsrMatrix X I J)) = none := by
  simp [mk?, CompressedLayout.mk?, h]

theorem mk?_isSome_iff (pointers : IndexArray (nI + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) :
    (mk? pointers indices values : Option (CsrMatrix X I J)).isSome ↔
      CompressedPattern.Valid nJ pointers indices := by
  by_cases h : CompressedPattern.Valid nJ pointers indices
  · simp [mk?_eq_some _ _ _ h, h]
  · simp [mk?_eq_none _ _ _ h, h]

@[simp] theorem nnz_ofValid (pointers : IndexArray (nI + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) (h : CompressedPattern.Valid nJ pointers indices) :
    (ofValid pointers indices values h : CsrMatrix X I J).nnz = k := rfl

/-- A matrix built by `mk?` has as many stored entries as the arrays. -/
theorem nnz_of_mk?_eq_some {pointers : IndexArray (nI + 1)} {indices : IndexArray k}
    {values : Tensor X (Fin k)} {A : CsrMatrix X I J} (h : mk? pointers indices values = some A) :
    A.nnz = k := by
  by_cases hv : CompressedPattern.Valid nJ pointers indices
  · rw [mk?_eq_some _ _ _ hv] at h
    cases h
    rfl
  · rw [mk?_eq_none _ _ _ hv] at h
    cases h

/-- The last row pointer is the number of stored entries. -/
theorem getElem_pointers_last (A : CsrMatrix X I J) : A.pointers[nI] = A.nnz :=
  A.pattern.getElem_pointers_last

/-- The number of stored entries is at most `nI * nJ`: the positions are distinct and below it. -/
theorem nnz_le (A : CsrMatrix X I J) : A.nnz ≤ nI * nJ := by
  have h := A.toSparseVector.pattern.sorted
  have hb := A.toSparseVector.pattern.bounded
  have hinj := IndexArray.Lemmas.Sorted.injective h
  have := Fintype.card_le_of_injective (fun k : Fin A.nnz => (⟨_, hb k⟩ : Fin (nI * nJ))) fun a b e =>
    hinj (congrArg Fin.val e)
  simpa using this

section Construct

variable [Zero X]

omit [Zero X] in
@[simp] theorem nnz_ofSparseVector (v : SparseVector X (I × J)) : (ofSparseVector v).nnz = v.nnz :=
  rfl

@[simp] theorem nnz_ofDense [BEq X] (x : Tensor X (I × J)) :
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
    A.toCoo.indices[k.1]'k.2 = A.indices[k] + nJ * (A.pattern.outer k).1 :=
  CompressedPattern.Lemmas.getElem_toLinear A.pattern k

end Construct

section OfCoo

variable [AddCommMonoid X]

/-- The entry of `ofCoo x` is the sum of the values of the triples at that position. -/
theorem getElem_ofCoo (x : CooTensor X (I × J)) (i : I) (j : J) :
    (ofCoo x : CsrMatrix X I J)[(i, j)] = ∑ k : Fin x.nnz with x.indices[k] = (toFin (i, j)).1, x.values[k] := by
  rw [← getElem_toDense, toDense_ofCoo, CooTensor.Lemmas.getElem_toDense_eq_sum]

end OfCoo

end CsrMatrix

end NumLean
