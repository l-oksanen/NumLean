/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexArrayLemmas
public import Mathlib.Data.List.Sort

/-!
# Membership in a sorted `IndexArray`

The facts on sorted `IndexArray`s behind the membership and the equality of `SparseVector.Pattern`
(`NumLean/Sparse/SparseVector/Pattern.lean`):

* `decideMem a h v`: whether `v` is an entry of the sorted array `a`, decided by the search `findSorted`;
* `sortedLT_toList`: the entries of a sorted array, as a list, are strictly increasing;
* `eq_of_mem`: two sorted arrays with the same entries have the same length and are equal.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

variable {p q : Nat}

/-- Membership in a sorted array is decided by the search. -/
def decideMem (a : IndexArray p) (h : a.Sorted 0 p) (v : Nat) : Decidable (∃ k : Fin p, a[k] = v) :=
  match e : a.findSorted 0 p v with
  | some k => isTrue ⟨k, ((IndexArray.Lemmas.findSorted_eq_some_iff h v k).1 e).2.2⟩
  | none => isFalse fun ⟨k, hk⟩ =>
      (IndexArray.Lemmas.findSorted_eq_none_iff h v).1 e k (Nat.zero_le _) k.2 hk

theorem sortedLT_toList (a : IndexArray p) (h : a.Sorted 0 p) : a.toList.SortedLT := by
  rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (Nat.zero_le _) hij (by simpa using hj)
  simpa using this

/-- Two sorted arrays with the same entries have the same length and are equal. -/
theorem eq_of_mem {a : IndexArray p} {b : IndexArray q} (ha : a.Sorted 0 p) (hb : b.Sorted 0 q)
    (h : ∀ v, (∃ k : Fin p, a[k] = v) ↔ ∃ k : Fin q, b[k] = v) : p = q ∧ HEq a b := by
  have hl : a.toList = b.toList :=
    (sortedLT_toList a ha).eq_of_mem_iff (sortedLT_toList b hb) fun v => by
      rw [IndexArray.Lemmas.mem_toList, IndexArray.Lemmas.mem_toList]; exact h v
  have hpq : p = q := by simpa using congrArg List.length hl
  subst hpq
  exact ⟨rfl, heq_of_eq (IndexArray.Lemmas.toList_injective hl)⟩

end SparseVector.Internal

end NumLean
