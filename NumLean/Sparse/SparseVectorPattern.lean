module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Sparse.Internal.SparseVector.Union

/-!
# `SparseVector.Pattern n`: the positions of the stored entries

The positions are the number of stored entries `nnz`, the `IndexArray` of the positions and the two facts
that make it a pattern, `Sorted` (strictly increasing, so no duplicates) and `Bounded` (every position is
below `n`). The pattern is data: equality is decidable by comparing the arrays.

* `p[k] : Fin n` is the `k`-th position, for `k < p.nnz` (a `GetElem` instance; `val_getElem` says its value
  is `p.indices[k]`).
* `v ∈ p` says that `v` is a position of `p`; it is decided by the search in the sorted indices.
* `empty n` has no position; `union p q` has the positions of both, each once (`mem_union`).
* `ext_of_mem`: patterns with the same positions are equal.
-/

@[expose] public section

namespace NumLean

universe u v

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

/-- The sorted union of the positions of two patterns, each once. The positions are
`Finset.sort` of the union of the two sets of indices, the indices are `IndexArray.ofFn n …` (the
storage is chosen from the bound `n`), and `nnz` is the number of positions. -/
def union (p q : Pattern n) : Pattern n :=
  ⟨(Internal.unionList p.indices q.indices).length,
    Internal.unionIndices n p.indices q.indices p.bounded q.bounded,
    Internal.sorted_unionIndices n _ _ p.bounded q.bounded,
    Internal.bounded_unionIndices n _ _ p.bounded q.bounded⟩

/-- The positions of the union are those of the two patterns. -/
theorem mem_union {p q : Pattern n} {v : Nat} : v ∈ p.union q ↔ v ∈ p ∨ v ∈ q :=
  Internal.exists_unionIndices_iff n p.indices q.indices p.bounded q.bounded v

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
