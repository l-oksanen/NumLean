/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Data.Fin.Foldl
public import NumLean.Tensor.Lookup
public import NumLean.Storage.IndexArrayLemmas
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lemmas of checked index tables

The theorems about `Tensor/Lookup.lean`, in the namespace `NumLean.Tensor.Lemmas`: for `LookupMap`
(`Lemmas.LookupMap`) `ext`, `mk?_eq_some`, `mk?_eq_none`, `get_val`, `getElem_table_lt`, `get_ofFn`, `getElem_table_ofFn`,
`get_identity`, `getElem_table_comp`, `get_comp`; and for the offsets, in `Lemmas.Offsets`: `mk?_eq_some`,
`mk?_eq_none`, `start_eq`, `finish_eq`, `getElem_zero`, `getElem_le_getElem`, `getElem_le`, `start_le_finish`,
`finish_le`, `start_le`, `start_mono`, `finish_mono`, `start_add_segmentLength`, `getElem_segment`, `sorted_segment`, `finish_le_start`, `lt_finish_segmentOf`, `finish_le_of_lt_segmentOf`,
`start_segmentOf_le`, `segmentOf_eq_iff`, `segmentOf_mono`, `segmentOf_segmentIndex`, `segmentIndex_injective`, `exists_segmentIndex_eq`,
`foldSegment_add_eq_add_sum` and `foldSegment_add_eq_sum` (the fold over a segment that adds is the sum over the positions of
the segment); the proof
obligations `start_add_segmentLength_le` of `Offsets.segment` and `Offsets.segmentIndex`, `bounded_table` of the table and
`exists_lt_finish` of `Offsets.segmentOf` are with their definitions; and for `StableSortOf`, in `Lemmas.StableSortOf`: `surjective`, `bijective`, `congr`, `eq_sort` (a stable
sort permutation is Mathlib's `Tuple.sort`), `comp` (the step of an LSD radix sort) and `sort` (`Tuple.sort` is a
stable sort permutation). The bound of the table of `LookupMap.comp`, `LookupMap.comp_bounded`, is with its definition.
-/

@[expose] public section

namespace NumLean.Tensor.Lemmas

namespace LookupMap

open NumLean.Tensor.LookupMap

variable {l m n : Nat}

/-- A table whose entries are all below `n` is accepted. -/
@[simp]
theorem mk?_eq_some (table : IndexArray m) (h : table.Bounded n) :
    mk? n table = some ⟨table, h⟩ := by
  simp [mk?, h]

/-- A table with an entry that is not below `n` is rejected. -/
theorem mk?_eq_none (table : IndexArray m) (h : ¬ table.Bounded n) : mk? n table = none := by
  simp [mk?, h]

/-- Two lookup maps with the same entries are equal. -/
theorem ext {a b : LookupMap m n} (h : ∀ i, a.get i = b.get i) : a = b := by
  obtain ⟨ta, ha⟩ := a
  obtain ⟨tb, hb⟩ := b
  obtain rfl : ta = tb := IndexArray.Lemmas.ext fun i => congrArg Fin.val (h i)
  rfl

@[simp]
theorem get_val (map : LookupMap m n) (i : Fin m) : (map.get i).1 = map.table[i] := rfl

theorem getElem_table_lt (map : LookupMap m n) (i : Fin m) : map.table[i] < n :=
  map.bounded i

@[simp]
theorem getElem_table_ofFn (f : Fin m → Fin n) (i : Fin m) : (ofFn f).table[i] = (f i).1 :=
  IndexArray.Lemmas.getElem_ofFn n _ _ i

@[simp]
theorem get_ofFn (f : Fin m → Fin n) (i : Fin m) : (ofFn f).get i = f i :=
  Fin.ext (getElem_table_ofFn f i)

@[simp]
theorem get_identity (n : Nat) (i : Fin n) : (identity n).get i = i := get_ofFn id i

/-- Entry `i` of the table of the composition is the entry of the table of `outer` at the entry `inner i`. -/
theorem getElem_table_comp (outer : LookupMap m n) (inner : LookupMap l m) (i : Fin l) :
    (outer.comp inner).table[i] = outer.table[inner.get i] :=
  Tensor.LookupMap.Internal.getElem_comp outer.table inner.table inner.bounded i

/-- Entry `i` of the composition is entry `inner i` of `outer`. -/
theorem get_comp (outer : LookupMap m n) (inner : LookupMap l m) (i : Fin l) :
    (outer.comp inner).get i = outer.get (inner.get i) :=
  Fin.ext (getElem_table_comp outer inner i)

end LookupMap

namespace Offsets

open NumLean.Tensor.Offsets

variable {nSegments nValues : Nat}

/-- A table that is valid offsets with last entry `nValues` is accepted. -/
theorem mk?_eq_some (table : IndexArray (nSegments + 1)) (h : table.OffsetsValid nValues)
    (hl : table[nSegments] = nValues) : mk? nValues table = some ⟨table, h, hl⟩ := by
  simp [mk?, h, hl]

/-- A table that is not valid offsets, or whose last entry is not `nValues`, is rejected. -/
theorem mk?_eq_none (table : IndexArray (nSegments + 1))
    (h : ¬ (table.OffsetsValid nValues ∧ table[nSegments] = nValues)) : mk? nValues table = none := by
  unfold mk?
  split_ifs with h1 h2
  · exact absurd ⟨h1, h2⟩ h
  · rfl
  · rfl

@[simp] theorem start_eq (o : Offsets nSegments nValues) (i : Fin nSegments) :
    o.start i = o.table[i.castSucc] := rfl

@[simp] theorem finish_eq (o : Offsets nSegments nValues) (i : Fin nSegments) :
    o.finish i = o.table[i.succ] := rfl

/-- The first offset is `0`. -/
theorem getElem_zero (o : Offsets nSegments nValues) : o.table[0]'(Nat.succ_pos _) = 0 :=
  o.valid.getElem_zero

/-- The offsets do not decrease. -/
theorem getElem_le_getElem (o : Offsets nSegments nValues) {i j : Fin (nSegments + 1)} (hij : i ≤ j) :
    o.table[i] ≤ o.table[j] :=
  IndexArray.Lemmas.OffsetsValid.le_of_le o.valid hij

/-- Every offset is at most `nValues`. -/
theorem getElem_le (o : Offsets nSegments nValues) (i : Fin (nSegments + 1)) : o.table[i] ≤ nValues :=
  o.valid.getElem_le i

/-- A segment starts at or before its end. -/
theorem start_le_finish (o : Offsets nSegments nValues) (i : Fin nSegments) : o.start i ≤ o.finish i :=
  getElem_le_getElem o (Fin.castSucc_le_succ i)

/-- A segment ends at or before `nValues`. -/
theorem finish_le (o : Offsets nSegments nValues) (i : Fin nSegments) : o.finish i ≤ nValues :=
  getElem_le o i.succ

/-- A segment starts at or before `nValues`. -/
theorem start_le (o : Offsets nSegments nValues) (i : Fin nSegments) : o.start i ≤ nValues :=
  (start_le_finish o i).trans (finish_le o i)

/-- The starts of the segments do not decrease. -/
theorem start_mono (o : Offsets nSegments nValues) {i j : Fin nSegments} (h : i ≤ j) : o.start i ≤ o.start j :=
  getElem_le_getElem o (Fin.castSucc_le_castSucc_iff.2 h)

/-- The ends of the segments do not decrease. -/
theorem finish_mono (o : Offsets nSegments nValues) {i j : Fin nSegments} (h : i ≤ j) : o.finish i ≤ o.finish j :=
  getElem_le_getElem o (Fin.succ_le_succ_iff.2 h)

/-- The segment is its start plus its length. -/
theorem start_add_segmentLength (o : Offsets nSegments nValues) (i : Fin nSegments) :
    o.start i + o.segmentLength i = o.finish i := by
  have := start_le_finish o i
  unfold segmentLength; omega

/-- Entry `k` of the segment `s` of `x` is `x[o.start s + k]`. -/
theorem getElem_segment (o : Offsets nSegments nValues) (x : IndexArray nValues) (s : Fin nSegments)
    (k : Fin (o.segmentLength s)) :
    (o.segment x s)[k] = x[(⟨o.start s + k.1, by
      have := start_add_segmentLength_le o s; omega⟩ : Fin nValues)] :=
  IndexArray.Lemmas.getElem_extract _ _ _ _ k

/-- The segment of an array that is sorted on the segment is sorted. -/
theorem sorted_segment (o : Offsets nSegments nValues) (x : IndexArray nValues) (s : Fin nSegments)
    (hx : x.Sorted (o.start s) (o.finish s)) : (o.segment x s).Sorted 0 (o.segmentLength s) :=
  IndexArray.Lemmas.Sorted.extract hx _ _ _ (Nat.le_refl _) (by
    have := start_add_segmentLength_le o s
    have := start_le_finish o s
    unfold segmentLength; omega)

/-- The segment of `k` ends after `k`. -/
theorem lt_finish_segmentOf (o : Offsets nSegments nValues) (k : Fin nValues) : k.1 < o.finish (o.segmentOf k) :=
  Fin.find_spec (p := fun s : Fin nSegments => k.1 < o.finish s) (exists_lt_finish o k)

/-- A segment before the segment of `k` ends at or before `k`. -/
theorem finish_le_of_lt_segmentOf (o : Offsets nSegments nValues) (k : Fin nValues) {s : Fin nSegments}
    (hs : s < o.segmentOf k) : o.finish s ≤ k.1 :=
  Nat.le_of_not_lt (Fin.find_min (p := fun s : Fin nSegments => k.1 < o.finish s) (exists_lt_finish o k) hs)

/-- The end of segment `s` is at or before the start of a later segment. -/
theorem finish_le_start (o : Offsets nSegments nValues) {s s' : Fin nSegments} (h : s < s') :
    o.finish s ≤ o.start s' :=
  getElem_le_getElem o (Fin.le_def.2 (by simp only [Fin.val_succ, Fin.val_castSucc]; exact h))

/-- The segment of `k` starts at or before `k`. -/
theorem start_segmentOf_le (o : Offsets nSegments nValues) (k : Fin nValues) : o.start (o.segmentOf k) ≤ k.1 := by
  generalize hs : o.segmentOf k = s
  rcases Nat.eq_zero_or_pos s.1 with h0 | hpos
  · have e : s.castSucc = (0 : Fin (nSegments + 1)) := Fin.ext (by simp [h0])
    rw [start_eq, e]
    have : o.table[(0 : Fin (nSegments + 1))] = 0 := getElem_zero o
    omega
  · have hlt : (⟨s.1 - 1, by omega⟩ : Fin nSegments) < o.segmentOf k := by
      rw [hs]; exact Fin.lt_def.2 (by show s.1 - 1 < s.1; omega)
    have h := finish_le_of_lt_segmentOf o k hlt
    have e : (⟨s.1 - 1, by omega⟩ : Fin nSegments).succ = s.castSucc := Fin.ext (by simp; omega)
    rw [finish_eq, e] at h
    exact h

/-- **The segment of a position.** `segmentOf k` is the segment `s` with `start s ≤ k < finish s`. -/
theorem segmentOf_eq_iff (o : Offsets nSegments nValues) (k : Fin nValues) (s : Fin nSegments) :
    o.segmentOf k = s ↔ o.start s ≤ k.1 ∧ k.1 < o.finish s := by
  constructor
  · rintro rfl
    exact ⟨start_segmentOf_le o k, lt_finish_segmentOf o k⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy (o.segmentOf k) s with h | h | h
    · have := finish_le_start o h
      have := lt_finish_segmentOf o k
      omega
    · exact h
    · exact absurd h2 (Nat.not_lt.2 (finish_le_of_lt_segmentOf o k h))

/-- The segment of a later position is not before the segment of an earlier one. -/
theorem segmentOf_mono (o : Offsets nSegments nValues) {k k' : Fin nValues} (h : k ≤ k') :
    o.segmentOf k ≤ o.segmentOf k' := by
  refine Fin.not_lt.1 fun hlt => ?_
  have := finish_le_start o hlt
  have := start_segmentOf_le o k
  have := lt_finish_segmentOf o k'
  have := Fin.le_def.1 h
  omega

/-- The position of the entry `t` of the segment `s` is in the segment `s`. -/
theorem segmentOf_segmentIndex (o : Offsets nSegments nValues) (s : Fin nSegments)
    (t : Fin (o.segmentLength s)) : o.segmentOf (o.segmentIndex s t) = s := by
  rw [segmentOf_eq_iff]
  have := start_add_segmentLength o s
  exact ⟨Nat.le_add_right _ _, by show o.start s + t.1 < o.finish s; omega⟩

/-- Different entries of a segment are different positions. -/
theorem segmentIndex_injective (o : Offsets nSegments nValues) (s : Fin nSegments) :
    Function.Injective (o.segmentIndex s) := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- Every position of the segment `s` is the position of an entry of it. -/
theorem exists_segmentIndex_eq (o : Offsets nSegments nValues) (s : Fin nSegments) (k : Fin nValues)
    (hk : o.segmentOf k = s) : ∃ t : Fin (o.segmentLength s), o.segmentIndex s t = k := by
  obtain ⟨h1, h2⟩ := (segmentOf_eq_iff o k s).1 hk
  have := start_add_segmentLength o s
  exact ⟨⟨k.1 - o.start s, by omega⟩, Fin.ext (show o.start s + (k.1 - o.start s) = k.1 by omega)⟩

/-- The fold over a segment that adds, from `a`, is `a` plus the sum of `g` over the positions `k` with
`segmentOf k = s`. -/
theorem foldSegment_add_eq_add_sum {Y : Type*} [AddCommMonoid Y] (o : Offsets nSegments nValues)
    (s : Fin nSegments) (a : Y) (g : Fin nValues → Y) :
    o.foldSegment s a (fun acc k => acc + g k) = a + ∑ k : Fin nValues with o.segmentOf k = s, g k := by
  rw [Offsets.foldSegment, Fin.foldl_add_eq_add_sum _ a (fun t => g (o.segmentIndex s t))]
  congr 1
  refine Finset.sum_bij (fun t _ => o.segmentIndex s t) (fun t _ => by simp [segmentOf_segmentIndex])
    (fun _ _ _ _ h => segmentIndex_injective o s h) (fun k hk => ?_) (fun t _ => rfl)
  obtain ⟨t, ht⟩ := exists_segmentIndex_eq o s k (by simpa using hk)
  exact ⟨t, Finset.mem_univ _, ht⟩

/-- **The fold over a segment that adds is the segment sum.** `foldSegment s 0 (· + g ·)` is the sum of `g` over the
positions `k` with `segmentOf k = s`. -/
theorem foldSegment_add_eq_sum {Y : Type*} [AddCommMonoid Y] (o : Offsets nSegments nValues)
    (s : Fin nSegments) (g : Fin nValues → Y) :
    o.foldSegment s 0 (fun acc k => acc + g k) = ∑ k : Fin nValues with o.segmentOf k = s, g k := by
  rw [foldSegment_add_eq_add_sum, zero_add]

end Offsets

/-! ## The specification of a sort permutation -/

namespace StableSortOf

variable {n : Nat} {key key' : Fin n → Nat} {σ : Fin n → Fin n}

theorem surjective (h : StableSortOf key σ) : Function.Surjective σ :=
  Finite.injective_iff_surjective.1 h.injective

theorem bijective (h : StableSortOf key σ) : Function.Bijective σ :=
  ⟨h.injective, surjective h⟩

theorem congr (h : StableSortOf key σ) (hk : ∀ i, key i = key' i) : StableSortOf key' σ where
  injective := h.injective
  monotone p q hpq := by simpa [← hk] using h.monotone p q hpq
  stable p q hpq he := h.stable p q hpq (by simpa [hk] using he)

/-- A stable sort permutation is Mathlib's `Tuple.sort`. -/
theorem eq_sort (h : StableSortOf key σ) (p : Fin n) : σ p = Tuple.sort key p := by
  have h' := (Tuple.eq_sort_iff (f := key) (σ := Equiv.ofBijective σ (bijective h))).2
    ⟨fun p q hpq => h.monotone p q hpq, fun p q hpq he => by
      rcases hpq.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (h.stable p q hlt he).le⟩
  exact congrArg (fun e : Equiv.Perm (Fin n) => e p) h'

/-- The key `d * M + low` with `low < M` is strictly monotone in `d`. -/
private theorem key_lt_of_lt {d d' M low low' : Nat} (hd : d < d') (hl : low < M) :
    d * M + low < d' * M + low' := by
  have : (d + 1) * M ≤ d' * M := Nat.mul_le_mul_right M hd
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- The step of the LSD radix sort: `σ` sorts by the lower key `low`, and `τ` sorts stably the digits
`d` read along `σ`, so that `σ ∘ τ` sorts by `d * M + low`. -/
theorem comp {low d : Fin n → Nat} {M : Nat} {σ τ : Fin n → Fin n} (hσ : StableSortOf low σ)
    (hτ : StableSortOf (fun p => d (σ p)) τ) (hlow : ∀ k, low k < M) :
    StableSortOf (fun k => d k * M + low k) (σ ∘ τ) where
  injective := hσ.injective.comp hτ.injective
  monotone p q hpq := by
    simp only [Function.comp]
    rcases hpq.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hd := hτ.monotone p q hlt.le
      rcases hd.eq_or_lt with he | hd
      · have := hτ.stable p q hlt he
        have := hσ.monotone _ _ this.le
        rw [he]
        exact Nat.add_le_add_left this _
      · exact (key_lt_of_lt hd (hlow _)).le
  stable p q hpq he := by
    simp only [Function.comp] at he ⊢
    have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (hlow (σ (τ p)))
    have key : ∀ k, (d k * M + low k) / M = d k ∧ (d k * M + low k) % M = low k := fun k =>
      (Nat.div_mod_unique hM).2 ⟨by rw [Nat.mul_comm M, Nat.add_comm], hlow k⟩
    have e1 := key (σ (τ p))
    have e2 := key (σ (τ q))
    rw [he] at e1
    obtain ⟨hd, hl⟩ : d (σ (τ p)) = d (σ (τ q)) ∧ low (σ (τ p)) = low (σ (τ q)) :=
      ⟨e1.1.symm.trans e2.1, e1.2.symm.trans e2.2⟩
    have hτpq := hτ.stable p q hpq hd
    exact hσ.stable _ _ hτpq hl

/-- Mathlib's `Tuple.sort key` is a stable sort permutation of `key`. -/
theorem sort (key : Fin n → Nat) : StableSortOf key (Tuple.sort key) where
  injective := (Tuple.sort key).injective
  monotone _ _ hpq := Tuple.monotone_sort key hpq
  stable _ _ hpq he :=
    lt_of_le_of_ne (Tuple.isStable_sort key hpq.le he) ((Tuple.sort key).injective.ne hpq.ne)

end StableSortOf

end NumLean.Tensor.Lemmas
