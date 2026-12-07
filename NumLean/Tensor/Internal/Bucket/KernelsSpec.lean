/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Bucket.Formula
public import NumLean.Tensor.Internal.Bucket.Kernels
public import NumLean.Tensor.Internal.CountOffsetsSpec
public import NumLean.Mathlib.Data.Fin.Foldl

/-!
# What the counting-sort kernel computes

`bucketKernel` of `Kernels.lean` counts the keys (`countOffsetsStore`), copies the offsets into cursors, and
fills the permutation and its inverse in source order (`bucketFillLoop`). The statements:

* `card_filter_lt_add_one_and_eq`: the number of positions before `t + 1` with the key `b` grows by one at
  `t` when the key of `t` is `b`;
* `bucketRank_injective`: the sorted positions of two source positions differ;
* `bucketFillLoop_spec`: from cursors at the offsets of the keys, the fill pushes the sorted position
  `bucketRank key k` of each source position `k` onto the inverse and writes `k` at it in the permutation.
  The loop is the fold of its steps (`rangeLoop_eq_foldl_dep`: the inverse is pushed at its size, tied to
  the counter), and after the positions `j < t` cursor `b` is the offset of `b` plus the number of those
  positions with key `b`; so the cursor read at `t` is `bucketRank key t`, at most `n < USize.size`, and the
  `UInt64` additions do not wrap. The writes land at distinct positions (`bucketRank_injective`);
* `bucketKernel_eq`: on the store of the keys of `keys`, all below `nBuckets`, a result of `bucketKernel`
  holds the counts of the keys below each bucket, the sorted position of every source position (the inverse),
  and the source position at every sorted position (the permutation).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger IndexArray.Internal

variable {ι μ : Type} [IndexInteger ι] [IndexInteger μ]

/-! ### Counting along the positions -/

section Count

variable {n : Nat}

/-- The number of positions before `t + 1` with the key `b` is that before `t`, plus one if the key of `t`
is `b`. -/
theorem card_filter_lt_add_one_and_eq (key : Fin n → Nat) (t : Fin n) (b : Nat) :
    (Finset.univ.filter fun j : Fin n => j.1 < t.1 + 1 ∧ key j = b).card =
      (Finset.univ.filter fun j : Fin n => j.1 < t.1 ∧ key j = b).card + if key t = b then 1 else 0 := by
  split_ifs with hb
  · rw [← Finset.card_insert_of_notMem (a := t) (by simp)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Nat.lt_succ_self _, hb⟩
      · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
  · rw [Nat.add_zero]
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
      · exact ⟨h, h2⟩
      · exact absurd ((congrArg key (Fin.ext h)).symm.trans h2) hb
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩

/-- Two source positions have different sorted positions. -/
theorem bucketRank_injective (key : Fin n → Nat) : Function.Injective (bucketRank key) := by
  intro a b e
  rw [bucketRank_eq_sort_symm, bucketRank_eq_sort_symm] at e
  exact (Tuple.sort key).symm.injective (Fin.ext e)

/-- The sorted position of `t` is the offset of its key plus the number of earlier positions with its key. -/
theorem bucketRank_eq_card_add_card (key : Fin n → Nat) (t : Fin n) :
    bucketRank key t =
      (Finset.univ.filter fun j : Fin n => key j < key t).card +
        (Finset.univ.filter fun j : Fin n => j.1 < t.1 ∧ key j = key t).card := rfl

end Count

/-! ### The fill -/

section Fill

/-- **The fill.** On the keys `sk`, whose reads at the positions `j < n` are `key j` (`hkey`), all below `mu`,
from cursors at the offsets of the keys (`hcur`: cursor `b` is the number of keys below `b`), an empty inverse
and a permutation store of `n` entries, `bucketFillLoop` gives an inverse whose entry `j` is the sorted
position `bucketRank key j`, and a permutation of `n` entries whose entry `bucketRank key j` is `j`. `μ` holds
the values up to `n` (`hμ`). -/
theorem bucketFillLoop_spec (sk : Store ι) (N : USize) (hN : N.toNat ≤ size sk) {n : Nat}
    (hNn : N.toNat = n) (key : Fin n → Nat)
    (hkey : ∀ (j : Fin n) (hj : j.1.toUSize.toNat < size sk), toNat (uget sk j.1.toUSize hj) = key j)
    (mu : USize) (hkb : ∀ j, key j < mu.toNat)
    (hμ : ∀ v, v < n + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (cursors : Buffer UInt64) (hc : mu.toNat ≤ cursors.size)
    (hcur : ∀ (b : Nat) (hb : b < mu.toNat),
      (cursors.get b (Nat.lt_of_lt_of_le hb hc)).toNat = (Finset.univ.filter fun j => key j < b).card)
    (perm : Store μ) (hp : size perm = N.toNat) (inv : Store μ) (hinv : size inv = (0 : USize).toNat) :
    let r := bucketFillLoop sk N hN mu cursors hc perm hp inv 0 hinv
    size r.1 = n ∧ (toList r.2).length = n ∧
      ∀ j : Fin n, (toList r.2)[j.1]? = some (bucketRank key j) ∧
        (toList r.1)[bucketRank key j]? = some j.1 := by
  intro r
  have hNs : N.toNat < USize.size := N.toNat_lt_size
  -- `ofNatUSize` with any `USize` of the value
  have hμ' : ∀ (v : Nat) (u : USize), u.toNat = v → v < n + 1 → toNat (ofNatUSize v u : μ) = v := by
    intro v u hu hv
    have : u = v.toUSize := by rw [← hu, Nat.toUSize_eq, USize.ofNat_toNat]
    subst this
    exact hμ v hv
  -- the state of the loop: the cursors, the permutation and the inverse
  let σ := { c : Buffer UInt64 // mu.toNat ≤ c.size } × { p : Store μ // size p = N.toNat } × Store μ
  let step : (k : USize) → k < N → σ → σ := fun k hk st =>
    have hk' : k.toNat < size sk := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hN
    if hx : toUSize (uget sk k hk') < mu then
      have hu : (toUSize (uget sk k hk')).toNat < st.1.1.size :=
        Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hx) st.1.2
      if hcu : (st.1.1.uget _ hu).toUSize < N then
        have hcp : (st.1.1.uget _ hu).toUSize.toNat < size st.2.1.1 := by
          rw [st.2.1.2]; exact USize.lt_iff_toNat_lt.mp hcu
        (⟨st.1.1.uset _ (st.1.1.uget _ hu + 1) hu, by rw [Buffer.Lemmas.size_uset]; exact st.1.2⟩,
          ⟨uset st.2.1.1 _ hcp (ofNatUSize k.toNat k), by rw [size_uset]; exact st.2.1.2⟩,
          push st.2.2 (ofNatUSize (st.1.1.uget _ hu).toNat (st.1.1.uget _ hu).toUSize))
      else (st.1, st.2.1, push st.2.2 (ofNatUSize 0 0))
    else (st.1, st.2.1, push st.2.2 (ofNatUSize 0 0))
  have hloop := rangeLoop_eq_foldl_dep N (fun k (st : σ) => size st.2.2 = k.toNat) (fun st => (st.2.1.1, st.2.2))
    (fun k st h => bucketFillLoop sk N hN mu st.1.1 st.1.2 st.2.1.1 st.2.1.2 st.2.2 k h) step
    (fun k hk st h => by
      simp only [step]
      split
      · split <;> simp only [size_push, h, USize.toNat_add_one_of_lt hk]
      · simp only [size_push, h, USize.toNat_add_one_of_lt hk])
    (fun k st h => by
      rw [bucketFillLoop]
      by_cases hk : k < N
      · simp only [hk, ↓reduceDIte, pushAt_eq, step]
        split
        · split <;> rfl
        · rfl
      · simp only [hk, ↓reduceDIte])
    0 (n := n) (by rw [USize.toNat_zero, Nat.sub_zero, hNn]) (⟨cursors, hc⟩, ⟨perm, hp⟩, inv) hinv
  have hr : r = _ := hloop
  rw [hr]
  have hn0 : N.toNat - (0 : USize).toNat = n := by rw [USize.toNat_zero, Nat.sub_zero, hNn]
  -- the number of keys below `b`
  let off : Nat → Nat := fun b => (Finset.univ.filter fun j => key j < b).card
  have hI := Fin.foldl_induction (n := n) (fun T (st : σ) =>
      (∀ (b : Nat) (hb : b < mu.toNat), (st.1.1.get b (Nat.lt_of_lt_of_le hb st.1.2)).toNat =
        off b + (Finset.univ.filter fun j : Fin n => j.1 < T ∧ key j = b).card) ∧
      size st.2.1.1 = n ∧ (toList st.2.2).length = T ∧
      (∀ j : Fin n, j.1 < T → (toList st.2.2)[j.1]? = some (bucketRank key j) ∧
        (toList st.2.1.1)[bucketRank key j]? = some j.1))
    (fun s t => step ((0 : USize).toNat + t.1).toUSize (toUSize_add_lt 0 N hn0 t.2) s)
    (⟨cursors, hc⟩, ⟨perm, hp⟩, inv) ?_ ?_
  · exact ⟨hI.2.1, hI.2.2.1, fun j => hI.2.2.2 j j.2⟩
  · refine ⟨fun b hb => ?_, hp.trans hNn, by simp [hinv], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    simp only [Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty, Nat.add_zero]
    exact hcur b hb
  · intro t st hst
    obtain ⟨hC, hS, hL, hE⟩ := hst
    have htn : t.1 < N.toNat := by omega
    have htu : t.1.toUSize.toNat = t.1 := USize.toNat_toUSize_of_lt _ (Nat.lt_trans htn hNs)
    have hts : t.1.toUSize.toNat < size sk := by rw [htu]; omega
    have hpos : ((0 : USize).toNat + t.1).toUSize = t.1.toUSize := by
      rw [USize.toNat_zero, Nat.zero_add]
    have hkt := hkey t hts
    have hkm := hkb t
    -- the key of `t`, as a `USize`
    have hxv : (toUSize (uget sk t.1.toUSize hts)).toNat = key t := by
      rw [toNat_toUSize _ (by rw [hkt]; have := mu.toNat_lt_size; omega), hkt]
    have hx : toUSize (uget sk t.1.toUSize hts) < mu := USize.lt_iff_toNat_lt.mpr (by rw [hxv]; exact hkm)
    have hu : (toUSize (uget sk t.1.toUSize hts)).toNat < st.1.1.size :=
      Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hx) st.1.2
    -- the cursor of the key of `t` is the sorted position of `t`
    have hrank := bucketRank_lt key t
    have hcv : (st.1.1.uget _ hu).toNat = bucketRank key t := by
      rw [Buffer.Lemmas.uget_eq_get]
      have : ∀ (i : Nat) (h1 : i < st.1.1.size), i = key t → (st.1.1.get i h1).toNat = bucketRank key t := by
        rintro i h1 rfl
        rw [hC _ hkm]
        rfl
      exact this _ _ hxv
    have hcuv : (st.1.1.uget _ hu).toUSize.toNat = bucketRank key t := by
      rw [UInt64.toNat_toUSize, hcv]
      exact Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)
    have hcu : (st.1.1.uget _ hu).toUSize < N := USize.lt_iff_toNat_lt.mpr (by rw [hcuv]; omega)
    simp only [step, hpos, hx, hcu, ↓reduceDIte]
    refine ⟨fun b hb => ?_, ?_, ?_, fun j hj => ?_⟩
    · rw [Buffer.Lemmas.get_uset_eq_ite, card_filter_lt_add_one_and_eq]
      by_cases e : key t = b
      · have e' : (toUSize (uget sk t.1.toUSize hts)).toNat = b := hxv.trans e
        simp only [e, e', ↓reduceIte]
        subst e
        rw [UInt64.toNat_add, hcv, UInt64.toNat_one, Nat.mod_eq_of_lt (by
          have := USize.size_le; omega), bucketRank_eq_card_add_card, Nat.add_assoc]
      · have e' : ¬ (toUSize (uget sk t.1.toUSize hts)).toNat = b := by rw [hxv]; exact e
        simp only [e, e', ↓reduceIte, Nat.add_zero]
        exact hC b hb
    · rw [size_uset, hS]
    · rw [toList_push, List.length_append, hL]; rfl
    · rw [toList_push, toList_uset _ _ _ _ (by rw [hS]; omega), hcuv]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · obtain ⟨h1, h2⟩ := hE j hj
        have hne : bucketRank key t ≠ bucketRank key j := fun e =>
          Nat.lt_irrefl j.1 (by rw [bucketRank_injective key e] at hj; exact hj)
        refine ⟨?_, ?_⟩
        · rw [List.getElem?_append_left (by omega)]; exact h1
        · rw [List.getElem?_set_ne hne]; exact h2
      · obtain rfl : j = t := Fin.ext hj
        refine ⟨?_, ?_⟩
        · rw [List.getElem?_append_right (by omega), hL, Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.some.injEq]
          exact (hμ' _ _ (hcuv.trans hcv.symm) (by rw [hcv]; omega)).trans hcv
        · rw [List.getElem?_set_self (by rw [length_toList, hS]; exact hrank)]
          simp only [Option.some.injEq]
          exact (hμ' _ _ rfl (by rw [htu]; omega)).trans htu

end Fill

/-! ### The kernel -/

/-- **The counting sort.** On the store `sk` of the keys `keys` (linked by `hlk`), all below `nBuckets`, a
result `(perm, inv, offs)` of `bucketKernel` is the stable counting sort of the keys `key i = keys[i]`:

* entry `s` of the offsets `offs` is the number of positions `k` with `key k < s`, the body of
  `countOffsetsFormula`;
* entry `k` of the inverse `inv` is the sorted position `bucketRank key k` of the source position `k`;
* entry `bucketRank key k` of the permutation `perm` is the source position `k`.

`μ` holds the values up to `n` (`hμ`, as in `countOffsetsKernel_eq`). -/
theorem bucketKernel_eq (μ : Type) [IndexInteger μ] {n : Nat} (keys : IndexArray n) (sk : Store ι)
    (hk : size sk = n) (hlk : Quot.mk _ (wrap sk hk) = keys) (nBuckets : Nat) (h : keys.Bounded nBuckets)
    (hμ : ∀ v, v < n + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    {perm inv : IndexArray.Storage n} {offs : IndexArray.Storage (nBuckets + 1)}
    (hr : bucketKernel μ sk hk nBuckets = some (perm, inv, offs)) :
    let key : Fin n → Nat := fun i => keys[i]
    (∀ s : Fin (nBuckets + 1), offs.get s = (Finset.univ.filter fun k : Fin n => key k < s.1).card) ∧
      (∀ k : Fin n, inv.get k = bucketRank key k) ∧
      (∀ k : Fin n, perm.get ⟨bucketRank key k, bucketRank_lt key k⟩ = k.1) := by
  intro key
  unfold bucketKernel at hr
  split at hr
  · rename_i hfit
    dsimp only at hr
    split at hr
    · rename_i hoffs
      split at hr
      · rename_i hsz
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        have hn := hfit.2
        have hnu : n.toUSize.toNat = n := USize.toNat_toUSize_of_lt _ hn
        have hsu : nBuckets.toUSize.toNat = nBuckets := USize.toNat_toUSize_of_lt _ hfit.1
        -- the offsets
        have hL := toList_countOffsetsStore μ keys sk hk hlk nBuckets h hμ hfit
        let offsStore := countOffsetsStore μ sk hk nBuckets hfit
        let cursors : Buffer UInt64 := IndexInteger.map (κ := UInt64) offsStore fun x => IndexInteger.cast x
        have hcs : cursors.size = nBuckets + 1 := (size_map (κ := UInt64) offsStore _).trans hoffs
        -- the cursors start at the offsets
        have hcur : ∀ (b : Nat) (hb : b < nBuckets.toUSize.toNat),
            (cursors.get b (by omega)).toNat = (Finset.univ.filter fun j => key j < b).card := by
          intro b hb
          rw [hsu] at hb
          have hbu : b.toUSize.toNat = b := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
          have hbo : b.toUSize.toNat < size offsStore := by rw [hbu, hoffs]; omega
          have hval : toNat (uget offsStore b.toUSize hbo) = (Finset.univ.filter fun j => key j < b).card := by
            rw [← getElem_toList, List.getElem_of_eq hL, List.getElem_map, List.getElem_range, hbu]
          have hκ : ∀ v, v < USize.size → toNat (ofNatUSize v v.toUSize : UInt64) = v :=
            fun v hv => toNat_ofNatUSize_uint64_of_le (bound := USize.size) le_rfl v hv
          have : ∀ (i : Nat) (hi : i < cursors.size), i = b.toUSize.toNat →
              (cursors.get i hi).toNat = (Finset.univ.filter fun j => key j < b).card := by
            rintro i hi rfl
            rw [← toNat_uget_uint64 cursors b.toUSize hi]
            show toNat (uget (map (κ := UInt64) offsStore fun x => IndexInteger.cast x) b.toUSize _) = _
            rw [uget_map (hk := hbo), toNat_cast_of_lt hκ _ (by
              rw [hval]; have := (Finset.card_le_univ (Finset.univ.filter fun j => key j < b)).trans_eq
                (Fintype.card_fin n); omega), hval]
          exact this _ _ hbu.symm
        have hF := bucketFillLoop_spec sk n.toUSize (by rw [hnu, hk]) hnu key
          (fun j hj => by
            rw [toNat_uget_eq_entry hlk _ hj]
            show _ = keys[j]
            congr 1
            exact Fin.ext (USize.toNat_toUSize_of_lt _ (by omega)))
          nBuckets.toUSize (fun j => by rw [hsu]; exact h j) hμ cursors (by rw [hcs, hsu]; omega) hcur
          (ofUFn (ι := μ) n fun _ _ => ofNatUSize 0 0) (by rw [size_ofUFn, hnu])
          (emptyWithCapacity (ι := μ) n) (by rw [size_emptyWithCapacity]; rfl)
        dsimp only at hF
        obtain ⟨_, _, hE⟩ := hF
        refine ⟨fun s => ?_, fun k => ?_, fun k => ?_⟩
        · rw [get_wrap_eq_getElem_toList, List.getElem_of_eq hL, List.getElem_map, List.getElem_range]
        · rw [get_wrap_eq_getElem_toList]
          obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp (hE k).1
          exact e
        · rw [get_wrap_eq_getElem_toList]
          obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp (hE k).2
          exact e
      · exact absurd hr (by simp)
    · exact absurd hr (by simp)
  · exact absurd hr (by simp)

end Tensor.Internal

end NumLean
