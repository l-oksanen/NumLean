module

public import NumLean.Sparse.SparseVector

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

namespace Pattern

variable {n : Nat}

@[simp] theorem union_self (p : Pattern n) : p.union p = p :=
  ext_of_mem fun _ => by rw [mem_union]; exact or_self_iff

theorem union_comm (p q : Pattern n) : p.union q = q.union p :=
  ext_of_mem fun _ => by rw [mem_union, mem_union]; exact or_comm

theorem mem_union_left {p q : Pattern n} {v : Nat} (h : v ∈ p) : v ∈ p.union q :=
  mem_union.2 (Or.inl h)

theorem mem_union_right {p q : Pattern n} {v : Nat} (h : v ∈ q) : v ∈ p.union q :=
  mem_union.2 (Or.inr h)

/-- The positions of a pattern are ordered as their numbers: `p[k] < p[k']` iff `k < k'`, from
`sorted`. -/
theorem getElem_lt_getElem_iff (p : Pattern n) {k k' : Fin p.nnz} : p[k] < p[k'] ↔ k < k' := by
  simp only [Fin.lt_def, Fin.getElem_fin, val_getElem]
  refine ⟨fun h => ?_, fun h => p.sorted k k' (Nat.zero_le _) h k'.2⟩
  by_contra hk
  rcases (Nat.le_of_not_lt hk).lt_or_eq with h' | h'
  · exact Nat.lt_asymm h (p.sorted k' k (Nat.zero_le _) h' k.2)
  · exact Nat.lt_irrefl _ (by rw [Fin.ext h'] at h; exact h)

/-- Distinct numbers are distinct positions. -/
theorem getElem_injective (p : Pattern n) : Function.Injective fun k : Fin p.nnz => p[k] :=
  fun k k' h => by
    by_contra hne
    have h : p[k] = p[k'] := h
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact lt_irrefl _ (h ▸ (getElem_lt_getElem_iff p).2 hl)
    · exact lt_irrefl _ (h ▸ (getElem_lt_getElem_iff p).2 hl)

/-- A pattern of a vector of length `n` has at most `n` positions. -/
theorem nnz_le (p : Pattern n) : p.nnz ≤ n := by
  simpa using Fintype.card_le_of_injective _ (getElem_injective p)

end Pattern

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

/-- The entry at the position `indices[k]` is `values[k]`. -/
theorem getElem_index (x : SparseVector X I) (k : Fin x.nnz) :
    x[(fromFin ⟨x.indices[k], x.pattern.bounded k⟩ : I)] = x.values[k] := by
  rw [getElem_eq_get, get, IndexType.toFin_fromFin,
    IndexArray.Lemmas.findSorted_getElem x.pattern.sorted k (Nat.zero_le _) k.2]
  rfl

/-- A position that is no stored position holds `0`. -/
theorem getElem_of_forall_ne (x : SparseVector X I) (i : I)
    (h : ∀ k : Fin x.nnz, x.indices[k] ≠ (toFin i).1) : x[i] = 0 := by
  rw [getElem_eq_get, get,
    IndexArray.Lemmas.findSorted_eq_none_of_forall_ne x.pattern.sorted _ fun k _ _ => h k]
  rfl

omit [Zero X] in
/-- The search finds the position `k` exactly when `indices[k]` is the position `i`. -/
theorem findSorted_eq_some_iff (x : SparseVector X I) (i : I) (k : Fin x.nnz) :
    x.indices.findSorted 0 x.nnz (toFin i).1 = some k ↔ x.indices[k] = (toFin i).1 := by
  rw [IndexArray.Lemmas.findSorted_eq_some_iff x.pattern.sorted]
  exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, k.2, h⟩⟩

omit [Zero X] in
/-- The number of stored entries of `ofDense x` is the number of entries of `x` that are not `0`. -/
theorem nnz_ofDense [Zero X] [BEq X] (x : Tensor X I) :
    (ofDense x).nnz = (Finset.univ.filter fun i : I => !(x[i] == 0) = true).card :=
  (congrArg SparseVector.nnz (ofDense_eq x)).trans
    ((Internal.length_keptPositions nI _).trans
      (Internal.card_filter_fromFin fun i : I => !(x[i] == 0)))

omit [Zero X] in
theorem mk?_eq_some {k : Nat} (indices : IndexArray k) (values : Tensor X (Fin k))
    (hs : indices.Sorted 0 k) (hb : indices.Bounded nI) :
    mk? (I := I) indices values = some ⟨⟨k, indices, hs, hb⟩, values⟩ := by
  simp only [mk?, dite_eq_left (And.intro hs hb)]

omit [Zero X] in
theorem mk?_eq_none {k : Nat} (indices : IndexArray k) (values : Tensor X (Fin k))
    (h : ¬ (indices.Sorted 0 k ∧ indices.Bounded nI)) : mk? (I := I) indices values = none := by
  simp only [mk?, dite_eq_right h]

omit [Zero X] in
@[simp] theorem pattern_add [Add X] (x y : SparseVector X I) :
    (x + y).pattern = x.pattern.union y.pattern := by
  rw [add_def, add_eq]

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

/-- On the same pattern the merge is the sum of the values. -/
theorem addSamePattern_eq_add [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : SparseVector X I)
    (h : x.pattern = y.pattern) : x.addSamePattern y h = x + y :=
  ext_of_toDense _ _ (by
    rw [pattern_addSamePattern, pattern_add, ← h]
    exact (Pattern.ext_of_mem fun v => by rw [Pattern.mem_union]; exact or_self_iff).symm)
    ((toDense_addSamePattern x y h).trans (toDense_add x y).symm)

end Ops

end SparseVector

end NumLean
