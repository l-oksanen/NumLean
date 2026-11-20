module

public import NumLean.Sparse.SparseVector
public import NumLean.Sparse.Internal.SparseVector.GetEntry

/-!
# `SparseVector`: lemmas

The characterization of `x[i]` that does not mention the search: the stored positions hold the stored
values, every other position holds `0`. Through `IndexArray.Lemmas.findSorted_eq_some_iff` and
`IndexArray.Lemmas.findSorted_eq_none_iff` and the sortedness of the pattern.
-/

@[expose] public section

namespace NumLean

universe u v

namespace SparseVector

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

/-- The entry at the position `indices[k]` is `values[k]`. -/
theorem getElem_index (x : SparseVector X I) (k : Fin x.nnz) :
    x[(fromFin ⟨x.indices[k], x.pattern.bounded k⟩ : I)] = x.values[k] := by
  rw [getElem_eq_get, get, IndexType.toFin_fromFin,
    IndexArray.Lemmas.findSorted_getElem x.pattern.sorted k (Nat.zero_le _) k.2]

/-- A position that is no stored position holds `0`. -/
theorem getElem_of_forall_ne (x : SparseVector X I) (i : I)
    (h : ∀ k : Fin x.nnz, x.indices[k] ≠ (toFin i).1) : x[i] = 0 := by
  rw [getElem_eq_get, get,
    IndexArray.Lemmas.findSorted_eq_none_of_forall_ne x.pattern.sorted _ fun k _ _ => h k]

omit [Zero X] in
/-- The search finds the position `k` exactly when `indices[k]` is the position `i`. -/
theorem findSorted_eq_some_iff (x : SparseVector X I) (i : I) (k : Fin x.nnz) :
    x.indices.findSorted 0 x.nnz (toFin i).1 = some k ↔ x.indices[k] = (toFin i).1 := by
  rw [IndexArray.Lemmas.findSorted_eq_some_iff x.pattern.sorted]
  exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, k.2, h⟩⟩

omit [Zero X] in
/-- The number of stored entries of `ofDense x` is the number of entries of `x` that are not `0`. -/
theorem nnz_ofDense [Zero X] [BEq X] (x : Tensor X I) :
    (ofDense x).nnz = (Finset.univ.filter fun i : I => !(x[i] == 0) = true).card := by
  unfold ofDense
  exact (Lemmas.Pattern.nnz_filter _).trans (Internal.card_filter_fromFin fun i : I => !(x[i] == 0))

omit [Zero X] in
theorem mk?_eq_some {k : Nat} (indices : IndexArray k) (values : Tensor X (Fin k))
    (hs : indices.Sorted 0 k) (hb : indices.Bounded nI) :
    mk? (I := I) indices values = some ⟨⟨k, indices, hs, hb⟩, values⟩ := by
  simp only [mk?, dite_eq_left (And.intro hs hb)]

omit [Zero X] in
theorem mk?_eq_none {k : Nat} (indices : IndexArray k) (values : Tensor X (Fin k))
    (h : ¬ (indices.Sorted 0 k ∧ indices.Bounded nI)) : mk? (I := I) indices values = none := by
  simp only [mk?, dite_eq_right h]

@[simp] theorem pattern_add [Add X] (x y : SparseVector X I) :
    (x + y).pattern = x.pattern.union y.pattern := by
  rw [add_def]
  unfold add
  rfl

/-- Two vectors with the same pattern and the same dense vector are equal. -/
theorem ext_of_toDense (x y : SparseVector X I) (hp : x.pattern = y.pattern)
    (hd : toDense x = toDense y) : x = y := by
  obtain ⟨px, vx⟩ := x
  obtain ⟨py, vy⟩ := y
  cases hp
  congr 1
  exact Tensor.Lemmas.ext fun k => by
    have h1 := getElem_toDense_index (⟨px, vx⟩ : SparseVector X I) k
    have h2 := getElem_toDense_index (⟨px, vy⟩ : SparseVector X I) k
    rw [← h1, ← h2, hd]

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

omit [Zero X] in
@[simp] theorem pattern_smul (a : K) (x : SparseVector X I) : (a • x).pattern = x.pattern := rfl

omit [Zero X] in
@[simp] theorem pattern_neg (x : SparseVector X I) : (-x).pattern = x.pattern := rfl

omit [Zero X] in
@[simp] theorem pattern_addSamePattern (x y : SparseVector X I) (h : x.pattern = y.pattern) :
    (x.addSamePattern y h).pattern = x.pattern := rfl

variable [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem toDense_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (a : K) (x : SparseVector X I) :
    toDense (a • x) = a • toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [getElem_toDense, Tensor.Lemmas.getElem_smul, getElem_toDense, getElem_eq_get, getElem_eq_get,
      Internal.get_eq_entry, Internal.get_eq_entry]
    exact Tensor.Internal.entry_map x.values (x.indices.findSorted 0 x.nnz (toFin i).1) _ (a • ·)
      (HasFlatRepr.smul_zero_of_flat a) fun k => Tensor.Lemmas.getElem_smul a x.values k

theorem toDense_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (x : SparseVector X I) :
    toDense (-x) = -toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [getElem_toDense, Tensor.Lemmas.getElem_neg, getElem_toDense, getElem_eq_get, getElem_eq_get,
      Internal.get_eq_entry, Internal.get_eq_entry]
    exact Tensor.Internal.entry_map x.values (x.indices.findSorted 0 x.nnz (toFin i).1) _ Neg.neg
      HasFlatRepr.neg_zero_of_flat fun k => Tensor.Lemmas.getElem_neg x.values k

theorem toDense_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : SparseVector X I)
    (h : x.pattern = y.pattern) : toDense (x.addSamePattern y h) = toDense x + toDense y := by
  obtain ⟨px, vx⟩ := x
  obtain ⟨py, vy⟩ := y
  cases h
  refine Tensor.Lemmas.ext fun i => ?_
  rw [getElem_toDense, Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense, getElem_eq_get,
    getElem_eq_get, getElem_eq_get, Internal.get_eq_entry, Internal.get_eq_entry, Internal.get_eq_entry]
  exact Tensor.Internal.entry_add vx (px.indices.findSorted 0 px.nnz (toFin i).1) vy _
    HasFlatRepr.add_zero_of_flat fun k => Tensor.Lemmas.getElem_add _ _ k

/-- `axpy` is the dense `a • toDense x + y`. -/
theorem axpy_eq [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]
    (a : K) (x : SparseVector X I) (y : Tensor X I) : x.axpy a y = a • toDense x + y :=
  Tensor.Lemmas.ext fun i => by
    have e : x.axpy a y = Internal.axpyFormula a x.pattern x.values y := by
      rw [Lemmas.axpy_eq_axpyImpl]
      exact Internal.axpy_eq_formula a x.pattern x.values y
    have h := congrArg (fun t => t[i]) (e.trans (Internal.axpyFormula_eq a x.pattern x.values y))
    simp only [Tensor.Lemmas.getElem_add, Tensor.Lemmas.getElem_smul, Internal.toDenseFormula,
      Tensor.Lemmas.getElem_ofFn] at h
    rw [Tensor.Lemmas.getElem_add, Tensor.Lemmas.getElem_smul, getElem_toDense, getElem_eq_get,
      Internal.get_eq_entry]
    exact h

/-- On the same pattern the merge is the sum of the values. -/
theorem addSamePattern_eq_add [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : SparseVector X I)
    (h : x.pattern = y.pattern) : x.addSamePattern y h = x + y :=
  ext_of_toDense _ _ (by
    rw [pattern_addSamePattern, pattern_add, ← h]
    exact (Lemmas.Pattern.ext_of_mem fun v => by rw [Lemmas.Pattern.mem_union]; exact or_self_iff).symm)
    ((toDense_addSamePattern x y h).trans (toDense_add x y).symm)

end Ops

end SparseVector

end NumLean
