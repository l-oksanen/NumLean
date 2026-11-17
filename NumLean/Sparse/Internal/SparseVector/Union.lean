module

public import NumLean.Storage.IndexArrayLemmas
public import Mathlib.Data.Finset.Sort

/-!
# `SparseVector.Pattern.union`: the sorted union of two index sets

The facts behind `Pattern.union` and the membership of a pattern (`NumLean/Sparse/SparseVector.lean`),
stated on `IndexArray`s so that they do not mention `Pattern`: the set of the entries of an array, the
sorted list of the union of two such sets and its `IndexArray`, membership decided by the search, and
the fact that a sorted array is determined by the set of its entries, its length included.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

variable {n p q : Nat}

/-- The set of the entries of `a`. -/
def entrySet (a : IndexArray p) : Finset Nat := Finset.univ.image fun k : Fin p => a[k]

theorem mem_entrySet (a : IndexArray p) (v : Nat) : v ∈ entrySet a ↔ ∃ k : Fin p, a[k] = v := by
  simp [entrySet]

/-- The entries of `a` and of `b` in increasing order, each once. -/
def unionList (a : IndexArray p) (b : IndexArray q) : List Nat :=
  (entrySet a ∪ entrySet b).sort (· ≤ ·)

theorem mem_unionList (a : IndexArray p) (b : IndexArray q) (v : Nat) :
    v ∈ unionList a b ↔ (∃ k : Fin p, a[k] = v) ∨ ∃ k : Fin q, b[k] = v := by
  simp [unionList, Finset.mem_sort, mem_entrySet]

/-- The sorted union as an `IndexArray`; the storage is chosen from the bound `n`. -/
def unionIndices (n : Nat) (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n) : IndexArray (unionList a b).length :=
  IndexArray.ofFn n (fun j => (unionList a b)[j]) fun j => by
    rcases (mem_unionList a b _).1 (List.getElem_mem j.2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hk ▸ ha k
    · exact hk ▸ hb k

theorem getElem_unionIndices (n : Nat) (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n) (j : Fin (unionList a b).length) :
    (unionIndices n a b ha hb)[j] = (unionList a b)[j] :=
  IndexArray.getElem_ofFn ..

theorem sorted_unionIndices (n : Nat) (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n) : (unionIndices n a b ha hb).Sorted 0 (unionList a b).length := by
  intro i j _ hij _
  rw [getElem_unionIndices, getElem_unionIndices]
  exact List.pairwise_iff_getElem.mp (Finset.sortedLT_sort _).pairwise i j i.2 j.2 hij

theorem bounded_unionIndices (n : Nat) (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n) : (unionIndices n a b ha hb).Bounded n := by
  intro j
  rw [getElem_unionIndices]
  rcases (mem_unionList a b _).1 (List.getElem_mem j.2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hk ▸ ha k
  · exact hk ▸ hb k

/-- The entries of the union array are those of the two arrays. -/
theorem exists_unionIndices_iff (n : Nat) (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n) (v : Nat) :
    (∃ j : Fin (unionList a b).length, (unionIndices n a b ha hb)[j] = v) ↔
      (∃ k : Fin p, a[k] = v) ∨ ∃ k : Fin q, b[k] = v := by
  rw [← mem_unionList, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, j.2, (getElem_unionIndices n a b ha hb j).symm.trans hj⟩
  · rintro ⟨j, hj, e⟩
    exact ⟨⟨j, hj⟩, (getElem_unionIndices n a b ha hb ⟨j, hj⟩).trans e⟩

/-- Membership in a sorted array is decided by the search. -/
def decideMem (a : IndexArray p) (h : a.Sorted 0 p) (v : Nat) : Decidable (∃ k : Fin p, a[k] = v) :=
  match e : a.findSorted 0 p v with
  | some k => isTrue ⟨k, ((IndexArray.findSorted_eq_some_iff h v k).1 e).2.2⟩
  | none => isFalse fun ⟨k, hk⟩ =>
      (IndexArray.findSorted_eq_none_iff h v).1 e k (Nat.zero_le _) k.2 hk

theorem sortedLT_toList (a : IndexArray p) (h : a.Sorted 0 p) : a.toList.SortedLT := by
  rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (Nat.zero_le _) hij (by simpa using hj)
  simpa using this

theorem mem_toList (a : IndexArray p) (v : Nat) : v ∈ a.toList ↔ ∃ k : Fin p, a[k] = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, e⟩
    exact ⟨⟨j, by simpa using hj⟩, by simpa using e⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp, by simpa using hk⟩

/-- Two sorted arrays with the same entries have the same length and are equal. -/
theorem eq_of_mem {a : IndexArray p} {b : IndexArray q} (ha : a.Sorted 0 p) (hb : b.Sorted 0 q)
    (h : ∀ v, (∃ k : Fin p, a[k] = v) ↔ ∃ k : Fin q, b[k] = v) : p = q ∧ HEq a b := by
  have hl : a.toList = b.toList :=
    (sortedLT_toList a ha).eq_of_mem_iff (sortedLT_toList b hb) fun v => by
      rw [mem_toList, mem_toList]; exact h v
  have hpq : p = q := by simpa using congrArg List.length hl
  subst hpq
  exact ⟨rfl, heq_of_eq (IndexArray.toList_injective hl)⟩

end SparseVector.Internal

end NumLean
