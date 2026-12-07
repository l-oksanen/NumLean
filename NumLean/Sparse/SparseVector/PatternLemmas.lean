/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.SparseVector.Pattern

/-!
# `SparseVector.Pattern`: lemmas

The theorems about `Sparse/SparseVector/Pattern.lean`, in the namespace `SparseVector.Lemmas.Pattern`. The
`@[csimp]` lemma `union_eq_unionImpl` is kept in that file.

* `val_getElem`: `p[k]` is the position `p.indices.table[k]`.
* `ext_of_mem`: patterns with the same positions are equal (`nnz` included).
* `mem_filter`, `nnz_filter` (the number of kept positions), `val_getElem_filter`: the positions of
  `Pattern.filter n keep`.
* `mk?_eq_some`, `mk?_eq_none`: `Pattern.mk?` checks that the indices are bounded and sorted.
* `mem_union`, `union_self`, `union_comm`, `mem_union_left`, `mem_union_right`: the positions of the union.
* `getElem_lt_getElem_iff`, `getElem_injective`, `nnz_le`: the positions are ordered as their numbers, so a
  pattern of a vector of length `n` has at most `n` of them.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Lemmas.Pattern

variable {n : Nat}

/-- `p[k]` is the position `p.indices.table[k]`, stated at the `Nat` index that `simp` normalises `p[k]` to. -/
@[simp] theorem val_getElem (p : SparseVector.Pattern n) (k : Fin p.nnz) :
    (p[k.1]'k.2).1 = p.indices.table[k] := rfl

/-- A pattern is determined by its set of positions (`nnz` included): a sorted array without
duplicates is determined by its set. -/
theorem ext_of_mem {p q : SparseVector.Pattern n} (h : ∀ v, v ∈ p ↔ v ∈ q) : p = q := by
  obtain ⟨a, ⟨x, hb⟩, hs⟩ := p
  obtain ⟨b, ⟨y, hb'⟩, hs'⟩ := q
  obtain ⟨rfl, hxy⟩ := SparseVector.Internal.eq_of_mem hs hs' h
  cases eq_of_heq hxy
  rfl

/-- The positions of `filter n keep` are the `v < n` with `keep v`. -/
theorem mem_filter {keep : Fin n → Bool} {v : Nat} :
    v ∈ SparseVector.Pattern.filter n keep ↔ ∃ h : v < n, keep ⟨v, h⟩ = true :=
  SparseVector.Internal.mem_keptIndices n keep v

/-- The number of positions of `filter n keep` is the number of kept positions. -/
theorem nnz_filter (keep : Fin n → Bool) :
    (SparseVector.Pattern.filter n keep).nnz = (Finset.univ.filter fun k : Fin n => keep k = true).card :=
  SparseVector.Internal.length_keptPositions n keep

/-- The `k`-th position of `filter n keep` is the `k`-th kept position. -/
theorem val_getElem_filter (keep : Fin n → Bool) (k : Fin (SparseVector.Pattern.filter n keep).nnz) :
    (SparseVector.Pattern.filter n keep).indices.table[k] = (((List.finRange n).filter keep)[k.1]'k.2).1 :=
  SparseVector.Internal.getElem_keptIndices n keep k

theorem mk?_eq_some {k : Nat} (indices : IndexArray k) (hs : indices.Sorted 0 k)
    (hb : indices.Bounded n) :
    SparseVector.Pattern.mk? (n := n) indices = some ⟨k, ⟨indices, hb⟩, hs⟩ := by
  unfold SparseVector.Pattern.mk?
  rw [Tensor.Lemmas.LookupMap.mk?_eq_some indices hb]
  simp [hs]

theorem mk?_eq_none {k : Nat} (indices : IndexArray k) (h : ¬ (indices.Sorted 0 k ∧ indices.Bounded n)) :
    SparseVector.Pattern.mk? (n := n) indices = none := by
  unfold SparseVector.Pattern.mk?
  by_cases hb : indices.Bounded n
  · have hs : ¬ indices.Sorted 0 k := fun hs => h ⟨hs, hb⟩
    rw [Tensor.Lemmas.LookupMap.mk?_eq_some indices hb]
    simp [hs]
  · rw [Tensor.Lemmas.LookupMap.mk?_eq_none indices hb]

/-- The positions of the union are those of the two patterns. -/
theorem mem_union {p q : SparseVector.Pattern n} {v : Nat} : v ∈ p.union q ↔ v ∈ p ∨ v ∈ q := by
  unfold SparseVector.Pattern.union
  rw [mem_filter]
  constructor
  · rintro ⟨h, hk⟩
    simpa using hk
  · intro h
    have hv : v < n :=
      h.elim (fun ⟨k, hk⟩ => hk ▸ p.indices.bounded k) (fun ⟨k, hk⟩ => hk ▸ q.indices.bounded k)
    exact ⟨hv, by simpa using h⟩

@[simp] theorem union_self (p : SparseVector.Pattern n) : p.union p = p :=
  ext_of_mem fun _ => by rw [mem_union]; exact or_self_iff

theorem union_comm (p q : SparseVector.Pattern n) : p.union q = q.union p :=
  ext_of_mem fun _ => by rw [mem_union, mem_union]; exact or_comm

theorem mem_union_left {p q : SparseVector.Pattern n} {v : Nat} (h : v ∈ p) : v ∈ p.union q :=
  mem_union.2 (Or.inl h)

theorem mem_union_right {p q : SparseVector.Pattern n} {v : Nat} (h : v ∈ q) : v ∈ p.union q :=
  mem_union.2 (Or.inr h)

/-- The positions of a pattern are ordered as their numbers: `p[k] < p[k']` iff `k < k'`, from
`sorted`. -/
theorem getElem_lt_getElem_iff (p : SparseVector.Pattern n) {k k' : Fin p.nnz} : p[k] < p[k'] ↔ k < k' := by
  simp only [Fin.lt_def, Fin.getElem_fin, val_getElem]
  refine ⟨fun h => ?_, fun h => p.sorted k k' (Nat.zero_le _) h k'.2⟩
  by_contra hk
  rcases (Nat.le_of_not_lt hk).lt_or_eq with h' | h'
  · exact Nat.lt_asymm h (p.sorted k' k (Nat.zero_le _) h' k.2)
  · exact Nat.lt_irrefl _ (by rw [Fin.ext h'] at h; exact h)

/-- Distinct numbers are distinct positions. -/
theorem getElem_injective (p : SparseVector.Pattern n) : Function.Injective fun k : Fin p.nnz => p[k] :=
  fun k k' h => by
    by_contra hne
    have h : p[k] = p[k'] := h
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact lt_irrefl _ (h ▸ (getElem_lt_getElem_iff p).2 hl)
    · exact lt_irrefl _ (h ▸ (getElem_lt_getElem_iff p).2 hl)

/-- A pattern of a vector of length `n` has at most `n` positions. -/
theorem nnz_le (p : SparseVector.Pattern n) : p.nnz ≤ n := by
  simpa using Fintype.card_le_of_injective _ (getElem_injective p)

end SparseVector.Lemmas.Pattern

end NumLean
