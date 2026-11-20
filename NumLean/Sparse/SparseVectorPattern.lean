module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Sparse.Internal.SparseVector.Add
public import Mathlib.Data.List.Sort

/-!
# `SparseVector.Pattern n`: the positions of the stored entries

The positions are the number of stored entries `nnz`, the `IndexArray` of the positions and the two facts
that make it a pattern, `Sorted` (strictly increasing, so no duplicates) and `Bounded` (every position is
below `n`). The pattern is data: equality is decidable by comparing the arrays.

* `p[k] : Fin n` is the `k`-th position, for `k < p.nnz` (a `GetElem` instance; `val_getElem` says its value
  is `p.indices[k]`).
* `v ∈ p` says that `v` is a position of `p`; it is decided by the search in the sorted indices.
* `empty n` has no position; `union p q` has the positions of both, each once (`mem_union`): they are the
  keys of the merge `mergeList` of the positions of the two patterns (`Internal/SparseVector/Add.lean`), the
  model of the merge kernel of `SparseVector.add`.
* `ext_of_mem`: patterns with the same positions are equal.

The facts on sorted `IndexArray`s behind the membership and `ext_of_mem` (`decideMem`, `sortedLT_toList`,
`eq_of_mem`) are stated first, in `SparseVector.Internal`.
-/

@[expose] public section

namespace NumLean

universe u v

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

/-- The positions of the stored entries of a vector of length `n`: `nnz` positions, strictly
increasing (sorted without duplicates) and all below `n`. -/
structure SparseVector.Pattern (n : Nat) where
  /-- The number of stored entries. -/
  nnz : Nat
  /-- The positions of the stored entries. -/
  indices : IndexArray nnz
  sorted : indices.Sorted 0 nnz
  bounded : indices.Bounded n

namespace SparseVector.Pattern

variable {n : Nat}

/-- Equality of patterns: the numbers of entries, then the arrays, decided by the loop over the
entries. It is a `def` and the instance only names it: in the body of an `instance` the compiler turns
the loop `Nat.decideForallFin` into a closure `pap` and the generic `Nat.allTR.loop`, and in a `def` it
specialises it to the packed loop. -/
def decideEq (p q : Pattern n) : Decidable (p = q) :=
  match p, q with
  | ⟨a, x, hs, hb⟩, ⟨b, y, hs', hb'⟩ =>
    if h : a = b then
      match b, h with
      | _, rfl =>
        decidable_of_iff (x = y) ⟨fun e => by subst e; rfl, fun e => by cases e; rfl⟩
    else
      isFalse fun e => h (by cases e; rfl)

instance : DecidableEq (Pattern n) := decideEq

/-- The pattern with no stored entry. -/
def empty (n : Nat) : Pattern n :=
  ⟨0, IndexArray.ofFn n (fun i : Fin 0 => i.elim0) (fun i => i.elim0), fun i => i.elim0,
    fun i => i.elim0⟩

/-- The `k`-th position of the pattern, as an index of the vector: `p[k] = ⟨p.indices[k], _⟩`. For
`k : Fin p.nnz`, core's `Fin` index instance gives `p[k]` too. -/
instance : GetElem (Pattern n) Nat (Fin n) (fun p k => k < p.nnz) where
  getElem p k h := ⟨p.indices[k], p.bounded ⟨k, h⟩⟩

/-- `p[k]` is the position `p.indices[k]`, stated at the `Nat` index that `simp` normalises `p[k]` to. -/
@[simp] theorem val_getElem (p : Pattern n) (k : Fin p.nnz) :
    (p[k.1]'k.2).1 = p.indices[k] := rfl

/-- `v` is a position of the pattern: `v = p.indices[k]` for some `k`. -/
instance : Membership Nat (Pattern n) := ⟨fun p v => ∃ k : Fin p.nnz, p.indices[k] = v⟩

/-- Membership is decided by the search in the sorted indices. -/
instance (v : Nat) (p : Pattern n) : Decidable (v ∈ p) :=
  Internal.decideMem p.indices p.sorted v

/-- The sorted union of the positions of two patterns, each once: the keys `Internal.unionKeys` of the merge
`Internal.mergeList` of the positions of `p` and of `q` (without values), the model of the merge kernel of
`SparseVector.add`. The indices are `IndexArray.ofFn n …` (the storage is chosen from the bound `n`), and `nnz`
is the number of positions. Sorted by `pairwise_mergeList`, bounded by `mem_keys_mergeList`. -/
def union (p q : Pattern n) : Pattern n :=
  let keys := Internal.unionKeys p.indices q.indices
  let a := keys.toArray
  have hb (j : Fin keys.length) : a[j.1]'(by simp [a]) < n :=
    Internal.lt_of_mem_unionKeys p.bounded q.bounded (by simp only [a, List.getElem_toArray]; exact List.getElem_mem j.2)
  ⟨keys.length, IndexArray.ofFn n (fun j => a[j.1]'(by simp [a])) hb,
    fun i j _ hij _ => by
      simp only [IndexArray.Lemmas.getElem_ofFn, a, List.getElem_toArray]
      exact List.pairwise_iff_getElem.1 (Internal.pairwise_unionKeys p.sorted q.sorted) i j i.2 j.2 hij,
    fun j => by
      simp only [IndexArray.Lemmas.getElem_ofFn]
      exact hb j⟩

/-- Entry `k` of the indices of the union is entry `k` of `Internal.unionKeys`. -/
theorem getElem_indices_union (p q : Pattern n) (k : Fin (p.union q).nnz) :
    (p.union q).indices[k] = (Internal.unionKeys p.indices q.indices)[k.1]'k.2 :=
  (IndexArray.Lemmas.getElem_ofFn ..).trans (List.getElem_toArray _)

/-- The positions of the union are those of the two patterns. -/
theorem mem_union {p q : Pattern n} {v : Nat} : v ∈ p.union q ↔ v ∈ p ∨ v ∈ q := by
  refine Iff.trans ?_ Internal.mem_unionKeys
  constructor
  · rintro ⟨k, rfl⟩
    rw [getElem_indices_union]
    exact List.getElem_mem _
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
    exact ⟨⟨k, hk⟩, getElem_indices_union p q ⟨k, hk⟩⟩

/-- A pattern is determined by its set of positions (`nnz` included): a sorted array without
duplicates is determined by its set. -/
theorem ext_of_mem {p q : Pattern n} (h : ∀ v, v ∈ p ↔ v ∈ q) : p = q := by
  obtain ⟨a, x, hs, hb⟩ := p
  obtain ⟨b, y, hs', hb'⟩ := q
  obtain ⟨rfl, hxy⟩ := Internal.eq_of_mem hs hs' h
  cases eq_of_heq hxy
  rfl

end SparseVector.Pattern

end NumLean
