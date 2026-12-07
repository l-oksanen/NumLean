/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas
public import NumLean.Sparse.Internal.SparseVector.MergeFormula
public import NumLean.Sparse.Internal.SparseVector.OfDenseFormula
public import NumLean.Sparse.Internal.SparseVector.Sorted

/-!
# `SparseVector.Pattern n`: the positions of the stored entries

The positions are the number of stored entries `nnz`, the `Tensor.LookupMap nnz n` of the positions (a table of `IndexArray`
entries that are all below `n`, `Tensor/Lookup.lean`) and the one fact of the pattern itself, `Sorted` (strictly
increasing, so no duplicates). The bound of the positions is `p.indices.bounded`. The pattern is data: equality is
decidable by comparing the tables (`decideEq`).

* `p[k] : Fin n` is the `k`-th position, `p.indices.get ⟨k, h⟩`, for `k < p.nnz` (a `GetElem` instance).
* `v ∈ p` says that `v` is a position of `p`; it is decided by the search in the sorted indices.
* `empty n` has no position; `filter n keep` has the positions `k` with `keep k`, in increasing order;
  `mk? indices` checks that `indices` is bounded by `n` (`Tensor.LookupMap.mk?`) and sorted.
* `union p q` has the positions of both, each once. Its definition is the formula
  `filter n fun k => decide (k.1 ∈ p) || decide (k.1 ∈ q)`; compiled code runs `unionImpl`, the merge of the two
  sorted arrays in `O(nnz p + nnz q)` (`Lemmas.Pattern.union_eq_unionImpl`, `@[csimp]`).

The theorems are in `Sparse/SparseVector/PatternLemmas.lean`, in `SparseVector.Lemmas.Pattern`: `mem_filter`,
`nnz_filter`, `mk?_eq_some`, `mem_union`, `union_comm`, `ext_of_mem` (patterns with the same positions are
equal), `getElem_lt_getElem_iff`, `nnz_le`. The proof obligation kept here is the `@[csimp]` lemma.
-/

@[expose] public section

namespace NumLean

universe u v

/-- The positions of the stored entries of a vector of length `n`: `nnz` positions, all below `n` (a lookup map) and
strictly increasing (sorted without duplicates). -/
structure SparseVector.Pattern (n : Nat) where
  /-- The number of stored entries. -/
  nnz : Nat
  /-- The positions of the stored entries. -/
  indices : Tensor.LookupMap nnz n
  sorted : indices.table.Sorted 0 nnz

namespace SparseVector.Pattern

variable {n : Nat}

/-- Equality of patterns: the numbers of entries, then the arrays, decided by the loop over the
entries. It is a `def` and the instance only names it: in the body of an `instance` the compiler turns
the loop `Nat.decideForallFin` into a closure `pap` and the generic `Nat.allTR.loop`, and in a `def` it
specialises it to the packed loop. -/
def decideEq (p q : Pattern n) : Decidable (p = q) :=
  match p, q with
  | ⟨a, x, hs⟩, ⟨b, y, hs'⟩ =>
    if h : a = b then
      match b, h with
      | _, rfl =>
        decidable_of_iff (x.table = y.table)
          ⟨fun e => by
            obtain ⟨t, _⟩ := x
            obtain ⟨t', _⟩ := y
            cases e
            rfl, fun e => by cases e; rfl⟩
    else
      isFalse fun e => h (by cases e; rfl)

instance : DecidableEq (Pattern n) := decideEq

/-- The pattern with no stored entry. -/
def empty (n : Nat) : Pattern n :=
  ⟨0, Tensor.LookupMap.ofFn fun i : Fin 0 => i.elim0, fun i => i.elim0⟩

/-- The `k`-th position of the pattern, as an index of the vector: `p[k] = p.indices.get ⟨k, _⟩`. For
`k : Fin p.nnz`, core's `Fin` index instance gives `p[k]` too. -/
instance : GetElem (Pattern n) Nat (Fin n) (fun p k => k < p.nnz) where
  getElem p k h := p.indices.get ⟨k, h⟩

/-- `v` is a position of the pattern: `v = p.indices.table[k]` for some `k`. -/
instance : Membership Nat (Pattern n) := ⟨fun p v => ∃ k : Fin p.nnz, p.indices.table[k] = v⟩

/-- Membership is decided by the search in the sorted indices. -/
instance (v : Nat) (p : Pattern n) : Decidable (v ∈ p) :=
  Internal.decideMem p.indices.table p.sorted v

/-- The positions `k` with `keep k`, in increasing order. The indices are `IndexArray.ofFn n …` (the storage
is chosen from the bound `n`), and `nnz` is the number of kept positions (`Lemmas.Pattern.nnz_filter`). -/
def filter (n : Nat) (keep : Fin n → Bool) : Pattern n :=
  let kept := (List.finRange n).filter keep
  ⟨kept.length, Tensor.LookupMap.ofFn fun j => kept[j],
    fun i j _ hij _ => by
      simp only [Tensor.Lemmas.LookupMap.getElem_table_ofFn]
      exact List.pairwise_iff_getElem.mp ((List.pairwise_lt_finRange n).filter keep) i j i.2 j.2 hij⟩

/-- The pattern with the positions `indices`, if they are bounded by `n` (`Tensor.LookupMap.mk?`, decided by
`IndexArray.isBounded`) and sorted (decided by `IndexArray.isSorted`). -/
def mk? {k : Nat} (indices : IndexArray k) : Option (Pattern n) :=
  match Tensor.LookupMap.mk? n indices with
  | some m => if h : m.table.Sorted 0 k then some ⟨k, m, h⟩ else none
  | none => none

/-- The sorted union of the positions of two patterns, each once: the logical definition. Compiled code runs
`unionImpl` (`Lemmas.Pattern.union_eq_unionImpl`). -/
def union (p q : Pattern n) : Pattern n :=
  filter n fun k => decide (k.1 ∈ p) || decide (k.1 ∈ q)

/-- The run-time body of `union`: the merge `Internal.mergeList` of the positions of `p` and of `q` (without
values), in `O(nnz p + nnz q)`. It is the model of the merge kernel of `SparseVector.add`. -/
def unionImpl (p q : Pattern n) : Pattern n :=
  ⟨_, ⟨Internal.unionIndices p.indices.table q.indices.table p.indices.bounded q.indices.bounded,
      Internal.bounded_unionIndices _ _ p.indices.bounded q.indices.bounded⟩,
    Internal.sorted_unionIndices _ _ p.indices.bounded q.indices.bounded p.sorted q.sorted⟩

/-! ### Proof obligations

`union` is `unionImpl`: both have the same positions, and a pattern is determined by its positions. -/

/-- Compiled code runs `union` as `unionImpl`. -/
@[csimp] theorem _root_.NumLean.SparseVector.Lemmas.Pattern.union_eq_unionImpl : @union = @unionImpl := by
  funext n p q
  have ext : ∀ r s : Pattern n,
      (∀ v, (∃ k : Fin r.nnz, r.indices.table[k] = v) ↔ ∃ k : Fin s.nnz, s.indices.table[k] = v) → r = s := by
    rintro ⟨a, ⟨x, hb⟩, hs⟩ ⟨b, ⟨y, hb'⟩, hs'⟩ h
    obtain ⟨rfl, hxy⟩ := Internal.eq_of_mem hs hs' h
    cases eq_of_heq hxy
    rfl
  refine ext _ _ fun v => ?_
  have hL : (∃ k : Fin (p.union q).nnz, (p.union q).indices.table[k] = v) ↔ v ∈ p ∨ v ∈ q := by
    refine (Internal.mem_keptIndices n _ v).trans ?_
    constructor
    · rintro ⟨h, hk⟩
      simpa using hk
    · intro h
      have hv : v < n :=
        h.elim (fun ⟨k, hk⟩ => hk ▸ p.indices.bounded k) (fun ⟨k, hk⟩ => hk ▸ q.indices.bounded k)
      exact ⟨hv, by simpa using h⟩
  have hR : (∃ k : Fin (p.unionImpl q).nnz, (p.unionImpl q).indices.table[k] = v) ↔ v ∈ p ∨ v ∈ q := by
    refine Iff.trans ?_ Internal.mem_unionKeys
    constructor
    · rintro ⟨k, rfl⟩
      exact (Internal.getElem_unionIndices _ _ p.indices.bounded q.indices.bounded k) ▸ List.getElem_mem _
    · intro h
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
      exact ⟨⟨k, hk⟩, Internal.getElem_unionIndices _ _ p.indices.bounded q.indices.bounded ⟨k, hk⟩⟩
  exact hL.trans hR.symm

end SparseVector.Pattern

end NumLean
