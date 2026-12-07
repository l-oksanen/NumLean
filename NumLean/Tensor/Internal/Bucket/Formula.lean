/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas
public import NumLean.Tensor.Internal.CountOffsetsDispatch
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The meaning of the counting sort

What the counting sort of `bucket?` computes, as formulas on the keys, before any kernel:

* `bucketRank key k`: the sorted position of the source position `k`, the number of positions with a smaller key plus
  the number of earlier positions with the same key. `bucketRank_lt` (it is below `n`) and `bucketRank_eq_sort_symm`
  (it is the inverse of Mathlib's `Tuple.sort key`: the inverse of a stable sort permutation, `StableSortOf`,
  `Tensor/Lookup.lean`, reads the keys in order).
* The offsets along a sort: for keys `keys` of any storage and a stable sort permutation `σ` of them,
  `lt_countOffsets_iff_of_sort` (the sorted positions below the offset `t` are those whose key is below `t`) and
  `countOffsets_le_and_lt_iff_of_sort` (the segment `s` of the offsets is the sorted positions whose key is `s`),
  stated on `Tensor.Internal.countOffsets`. The public forms, on `Tensor.countOffsets`, are in
  `Tensor/IndirectLemmas.lean`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

/-! ## The sorted position of a source position -/

section Rank

variable {n : Nat}

/-- The sorted position of the source position `k` in the stable sort of the keys `key`: the number of positions
with a smaller key plus the number of earlier positions with the same key. -/
def bucketRank (key : Fin n → Nat) (k : Fin n) : Nat :=
  (Finset.univ.filter fun j : Fin n => key j < key k).card +
    (Finset.univ.filter fun j : Fin n => j < k ∧ key j = key k).card

/-- The rank is the number of positions that come before `k` in the order of the pairs `(key, position)`. -/
theorem bucketRank_eq_card (key : Fin n → Nat) (k : Fin n) :
    bucketRank key k =
      (Finset.univ.filter fun j : Fin n => key j < key k ∨ (j < k ∧ key j = key k)).card := by
  rw [bucketRank, Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro j _ h1 h2
  omega

/-- The sorted position is a position. -/
theorem bucketRank_lt (key : Fin n → Nat) (k : Fin n) : bucketRank key k < n := by
  rw [bucketRank_eq_card]
  refine lt_of_lt_of_eq (Finset.card_lt_card (s := _) (t := Finset.univ) ⟨Finset.subset_univ _, fun h => ?_⟩)
    (by simp)
  have := h (Finset.mem_univ k)
  simp at this

/-- The sorted position of the source position `σ p` along a stable sort permutation `σ` is `p`. -/
theorem bucketRank_apply_of_sort {key : Fin n → Nat} {σ : Fin n → Fin n}
    (hσ : Tensor.StableSortOf key σ) (p : Fin n) : bucketRank key (σ p) = p.1 := by
  rw [bucketRank_eq_card, ← Fin.card_Iio p]
  refine (Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ i' _ h => hσ.injective h)
    (fun j hj => ?_)).symm
  · simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases (hσ.monotone i p hi.le).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hσ.stable i p hi h, h⟩
  · obtain ⟨i, rfl⟩ := (Tensor.Lemmas.StableSortOf.surjective hσ) j
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine lt_of_not_ge fun hpi => ?_
    rcases hj with h | ⟨h1, h2⟩
    · exact Nat.not_lt.2 (hσ.monotone p i hpi) h
    · rcases hpi.lt_or_eq with hlt | rfl
      · exact absurd (hσ.stable p i hlt h2.symm) (Fin.not_lt.2 h1.le)
      · exact absurd h1 (lt_irrefl _)

/-- The sorted position of a source position is the position of its preimage under Mathlib's `Tuple.sort`. -/
theorem bucketRank_eq_sort_symm (key : Fin n → Nat) (k : Fin n) :
    bucketRank key k = ((Tuple.sort key).symm k).1 := by
  have h := bucketRank_apply_of_sort (Tensor.Lemmas.StableSortOf.sort key) ((Tuple.sort key).symm k)
  rwa [Equiv.apply_symm_apply] at h

end Rank

/-! ## The offsets along a sort -/

section OffsetsOfSort

variable {n nBuckets : Nat} {keys : IndexArray n} (h : keys.Bounded nBuckets) {σ : Fin n → Fin n}

/-- The sorted positions below the offset `t` are those whose key is below `t`: the count of
`getElem_countOffsets` does not change along the bijection `σ`, and the keys read along `σ` are non-decreasing. -/
theorem lt_countOffsets_iff_of_sort (hσ : Tensor.StableSortOf (fun k => keys[k]) σ)
    (t : Fin (nBuckets + 1)) (p : Fin n) :
    p.1 < (countOffsets nBuckets keys h)[t] ↔ keys[σ p] < t.1 := by
  have hcard : (Finset.univ.filter fun k : Fin n => keys[k] < t.1).card =
      (Finset.univ.filter fun q : Fin n => keys[σ q] < t.1).card := by
    refine (Finset.card_bij (fun q _ => σ q) (fun q hq => ?_) (fun q _ q' _ h => hσ.injective h)
      (fun k hk => ?_)).symm
    · simpa using hq
    · obtain ⟨q, rfl⟩ := (Tensor.Lemmas.StableSortOf.surjective hσ) k
      exact ⟨q, by simpa using hk, rfl⟩
  have hm : Monotone fun q : Fin n => keys[σ q] := fun q q' hq => hσ.monotone q q' hq
  rw [getElem_countOffsets, hcard]
  constructor
  · intro hp
    refine Nat.lt_of_not_le fun hs => Nat.lt_irrefl p.1 (Nat.lt_of_lt_of_le hp ?_)
    refine ((Finset.card_le_card fun j hj => ?_).trans_eq (Fin.card_Iio p))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_Iio.2 (Fin.not_le.1 fun hpj => Nat.not_lt.2 (hs.trans (hm hpj)) hj)
  · intro hp
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self p.1) ((Fin.card_Iic p).symm.trans_le ?_)
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_of_le_of_lt (hm (Finset.mem_Iic.1 hj)) hp

/-- The segment `s` of the offsets is the sorted positions whose key is `s`. -/
theorem countOffsets_le_and_lt_iff_of_sort (hσ : Tensor.StableSortOf (fun k => keys[k]) σ)
    (s : Fin nBuckets) (p : Fin n) :
    (countOffsets nBuckets keys h)[s.castSucc] ≤ p.1 ∧ p.1 < (countOffsets nBuckets keys h)[s.succ] ↔
      keys[σ p] = s.1 := by
  rw [← Nat.not_lt, lt_countOffsets_iff_of_sort h hσ, lt_countOffsets_iff_of_sort h hσ]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

end OffsetsOfSort

end Tensor.Internal

end NumLean
