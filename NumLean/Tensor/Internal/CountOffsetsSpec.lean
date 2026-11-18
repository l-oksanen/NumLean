module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Fin
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Tensor.Internal.CountOffsets
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Storage.IndexIntegerLemmas

/-!
# What the counting loop of `Tensor.countOffsets` computes

`countLoop` of `CountOffsets.lean` adds one to the counter of each key `sk[k]`,
`k ≤ k' < n`, in place in a buffer of `m` counters. The statements are on the store of the keys and
its `USize` positions, with `Nat` counts:

* `toNat_get_countLoop_aux`: from the position `k` on, counter `s` of the result is its counter before plus the
  number of positions `k ≤ j < n` whose key is `s`, on a key function `key : Nat → Nat` that the reads of
  the store give (`hkey`), if every key is below `m` and no counter overflows;
* `toNat_get_countLoop`: starting from `Buffer.replicate m 0` at `k = 0`, counter `s < m` is the number of
  positions `j < n` whose key is `s`. The key of `j` is the value of the entry read at `j.toUSize`; the
  counters are `UInt64` and the number of keys is below `USize.size ≤ 2 ^ 64`, so the additions are exact
  by a proof;
* `size_prefixLoop`, `uget_prefixLoop_of_lt`, `toNat_uget_prefixLoop_of_le`: the prefix loop from `s`
  appends one entry per counter, keeps the entries before, and its new position `size out + t` holds the
  running total plus the counters `s ≤ s' ≤ s + t`, while the totals stay below `USize.size` (so the
  `USize` sum does not wrap) and the output entry type holds them;
* `sum_card_filter_eq_card_filter_lt`: the numbers of keys `i`, `i < t`, add up to the number of keys below
  `t`;
* `countOffsetsKernel_eq`: on the store of the keys of `keys`, all below `nBuckets`, a result of
  `countOffsetsKernel` is the count of the keys below each segment, the body of `countOffsetsFormula`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger IndexArray.Internal

variable {ι : Type} [IndexInteger ι]

section Steps

variable (sk : Store ι) (n : USize) (hn : n.toNat ≤ size sk) (m : Nat) (mu : USize)
  (hmu : mu.toNat = m)

/-- At `n`, `countLoop` returns its counters. -/
private theorem countLoop_of_not_lt (counts : Buffer UInt64) (hc : counts.size = m) (k : USize)
    (hk : ¬ k < n) : countLoop sk n hn m mu hmu counts hc k = ⟨counts, hc⟩ := by
  rw [countLoop]; simp only [hk, ↓reduceDIte]

/-- One step of `countLoop` below `n`, on a key below `mu`: add one to its counter. -/
private theorem countLoop_of_lt (counts : Buffer UInt64) (hc : counts.size = m) (k : USize)
    (hk : k < n) (hkn : k.toNat < size sk) (hx : toUSize (uget sk k hkn) < mu) :
    countLoop sk n hn m mu hmu counts hc k =
      countLoop sk n hn m mu hmu
        (counts.uset (toUSize (uget sk k hkn))
          (counts.uget (toUSize (uget sk k hkn)) (by
            rw [hc, ← hmu]; exact USize.lt_iff_toNat_lt.mp hx) + 1)
          (by rw [hc, ← hmu]; exact USize.lt_iff_toNat_lt.mp hx))
        (by rw [Buffer.size_uset]; exact hc) (k + 1) := by
  rw [countLoop]; simp only [hk, hx, ↓reduceDIte]

end Steps

/-- `countLoop` from the position `k` on: counter `s` is its counter before, plus the number of positions
`k ≤ j < n` whose key is `s`. `key` is the value of the entries of `sk` below `n` (`hkey`), all below `m`
(`hlt`); `hov` says that no counter overflows: its value plus the number of positions left is below
`2 ^ 64`. -/
theorem toNat_get_countLoop_aux (sk : Store ι) (n : USize) (hn : n.toNat ≤ size sk) (m : Nat)
    (mu : USize) (hmu : mu.toNat = m) (key : Nat → Nat)
    (hkey : ∀ (j : USize) (hj : j.toNat < size sk), j.toNat < n.toNat → toNat (uget sk j hj) = key j.toNat)
    (hlt : ∀ j, j < n.toNat → key j < m) (d : Nat) :
    ∀ (k : USize) (counts : Buffer UInt64) (hc : counts.size = m), n.toNat - k.toNat = d →
      (∀ (s : Nat) (hs : s < m), (counts.get s (by omega)).toNat + d < 2 ^ 64) →
      ∀ (r : { c : Buffer UInt64 // c.size = m }), countLoop sk n hn m mu hmu counts hc k = r →
      ∀ (s : Nat) (hs : s < m),
        (r.1.get s (by rw [r.2]; exact hs)).toNat =
          (counts.get s (by omega)).toNat +
            ((Finset.Ico k.toNat n.toNat).filter fun j => key j = s).card := by
  induction d with
  | zero =>
    intro k counts hc hd hov r hr s hs
    have hk : ¬ k < n := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [countLoop_of_not_lt sk n hn m mu hmu counts hc k hk] at hr
    subst hr
    have : Finset.Ico k.toNat n.toNat = ∅ := Finset.Ico_eq_empty (by omega)
    simp [this]
  | succ d ih =>
    intro k counts hc hd hov r hr s hs
    have hk : k < n := USize.lt_iff_toNat_lt.mpr (by omega)
    have hk1 := USize.lt_iff_toNat_lt.mp hk
    have hadd := USize.toNat_add_one_of_lt hk
    have hkn : k.toNat < size sk := Nat.lt_of_lt_of_le hk1 hn
    have hkk := hkey k hkn hk1
    have hlt' := hlt k.toNat hk1
    have hmu' : mu.toNat < USize.size := mu.toNat_lt_size
    have hu : (toUSize (uget sk k hkn)).toNat = key k.toNat := by
      rw [toNat_toUSize _ (by rw [hkk]; omega), hkk]
    have hx : toUSize (uget sk k hkn) < mu :=
      USize.lt_iff_toNat_lt.mpr (by rw [hu]; omega)
    have hcount : ((Finset.Ico k.toNat n.toNat).filter fun j => key j = s).card =
        ((Finset.Ico (k.toNat + 1) n.toNat).filter fun j => key j = s).card +
          if key k.toNat = s then 1 else 0 := by
      rw [← Finset.insert_Ico_add_one_left_eq_Ico hk1, Finset.filter_insert]
      by_cases e : key k.toNat = s
      · simp only [e, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
      · simp only [e, ↓reduceIte, Nat.add_zero]
    have hu' : (toUSize (uget sk k hkn)).toNat < counts.size := by
      rw [hc, ← hmu]; exact USize.lt_iff_toNat_lt.mp hx
    -- the counter of `key k` is incremented, the others are kept
    have hget : ∀ (s' : Nat) (hs' : s' < m),
        ((counts.uset (toUSize (uget sk k hkn))
            (counts.uget (toUSize (uget sk k hkn)) hu' + 1) hu').get s'
            (by rw [Buffer.size_uset]; omega)).toNat =
          (counts.get s' (by omega)).toNat + if key k.toNat = s' then 1 else 0 := by
      intro s' hs'
      simp only [Buffer.uset_eq_set]
      by_cases e : s' = (toUSize (uget sk k hkn)).toNat
      · have hov1 := hov s' hs'
        have hlt1 : (counts.get s' (by omega)).toNat + 1 < 2 ^ 64 := by omega
        have hk' : key k.toNat = s' := by rw [e, hu]
        simp only [hk', ↓reduceIte]
        subst e
        rw [Buffer.get_set_eq, Buffer.uget_eq_get, UInt64.toNat_add]
        simp only [UInt64.toNat_one]
        exact Nat.mod_eq_of_lt hlt1
      · have hk' : ¬ key k.toNat = s' := fun h => e (by rw [hu, h])
        rw [Buffer.get_set_ne _ _ _ _ _ e]
        simp [hk']
    have hov' : ∀ (s' : Nat) (hs' : s' < m),
        ((counts.uset (toUSize (uget sk k hkn))
            (counts.uget (toUSize (uget sk k hkn)) hu' + 1) hu').get s'
            (by rw [Buffer.size_uset]; omega)).toNat + d < 2 ^ 64 := by
      intro s' hs'
      rw [hget s' hs']
      have := hov s' hs'
      split_ifs <;> omega
    rw [countLoop_of_lt sk n hn m mu hmu counts hc k hk hkn hx] at hr
    have := ih (k + 1) _ (by rw [Buffer.size_uset]; exact hc) (by omega) hov' r hr s hs
    rw [this, hget s hs, hcount, hadd]
    omega

/-- The counters of `countLoop` from `Buffer.replicate m 0`: counter `s < m` of the result is the number of
positions `j < n` whose key `sk[j]` is `s`, if every key is below `m`. -/
theorem toNat_get_countLoop (sk : Store ι) (n : USize) (hn : n.toNat ≤ size sk) (m : Nat) (mu : USize)
    (hmu : mu.toNat = m)
    (hkeys : ∀ (j : USize) (hj : j.toNat < size sk), j.toNat < n.toNat → toNat (uget sk j hj) < m)
    (s : Nat) (hs : s < m) :
    ((countLoop sk n hn m mu hmu (Buffer.replicate m 0) (Buffer.size_replicate _ _) 0).1.get s
        (by rw [(countLoop sk n hn m mu hmu (Buffer.replicate m 0) (Buffer.size_replicate _ _) 0).2];
            exact hs)).toNat =
      (Finset.univ.filter fun j : Fin n.toNat =>
        toNat (uget sk j.1.toUSize (toNat_toUSize_lt_size_of_lt hn j.2)) = s).card := by
  -- the key of the position `j`, as a function of `Nat`s
  let key : Nat → Nat := fun j =>
    if h : j < n.toNat then toNat (uget sk j.toUSize (toNat_toUSize_lt_size_of_lt hn h)) else 0
  have hkey : ∀ (j : USize) (hj : j.toNat < size sk), j.toNat < n.toNat →
      toNat (uget sk j hj) = key j.toNat := by
    intro j hj hjn
    have hjj : j.toNat.toUSize = j :=
      USize.toNat_inj.mp (USize.toNat_toUSize_of_lt _ j.toNat_lt_size)
    simp only [key, hjn, ↓reduceDIte]
    rw [uget_congr sk hjj (toNat_toUSize_lt_size_of_lt hn hjn) hj]
  have hlt : ∀ j, j < n.toNat → key j < m := by
    intro j hj
    simp only [key, hj, ↓reduceDIte]
    exact hkeys _ _ (by rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans hj n.toNat_lt_size)]; exact hj)
  have hn64 : n.toNat < 2 ^ 64 := by
    have := n.toNat_lt_size
    rcases USize.size_eq with e | e <;> omega
  have := toNat_get_countLoop_aux sk n hn m mu hmu key hkey hlt n.toNat 0 (Buffer.replicate m 0)
    (Buffer.size_replicate _ _) (by simp) (by intro s hs; simp; exact hn64) _ rfl s hs
  rw [this]
  simp only [Buffer.get_replicate, UInt64.toNat_zero, Nat.zero_add, USize.toNat_zero]
  refine (Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_).symm
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.zero_le _, j.2⟩, ?_⟩
    simpa [key, j.2] using hj
  · intro j _ j' _ h
    exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    refine ⟨⟨j, hj.1.2⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [key, hj.1.2] using hj.2

/-! ### The prefix loop -/

section Prefix

variable {μ : Type} [IndexInteger μ] (counts : Buffer UInt64) (m : USize) (hm : m.toNat ≤ counts.size)

/-- At `m`, `prefixLoop` returns `out`. -/
private theorem prefixLoop_of_not_lt (total s : USize) (out : Store μ) (hout : size out = s.toNat + 1)
    (hs : ¬ s < m) : prefixLoop counts m hm total s out hout = out := by
  rw [prefixLoop]; simp only [hs, ↓reduceDIte]

/-- One step of `prefixLoop` below `m`: add the counter `s` to the total and push it. -/
private theorem prefixLoop_of_lt (total s : USize) (out : Store μ) (hout : size out = s.toNat + 1)
    (hs : s < m) :
    prefixLoop counts m hm total s out hout =
      prefixLoop counts m hm
        (total + (counts.uget s (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hs) hm)).toUSize) (s + 1)
        (push out (ofNatUSize
          (total + (counts.uget s (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hs) hm)).toUSize).toNat
          (total + (counts.uget s (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hs) hm)).toUSize)))
        (by rw [size_push, hout, USize.toNat_add_one_of_lt hs]) := by
  rw [prefixLoop]; simp only [hs, ↓reduceDIte, pushAt_eq]

/-- The prefix loop from `s` appends one entry per counter `s ≤ s' < m`. -/
theorem size_prefixLoop (total s : USize) (out : Store μ) (hout : size out = s.toNat + 1) :
    size (prefixLoop counts m hm total s out hout) = size out + (m.toNat - s.toNat) := by
  by_cases hs : s < m
  · have h1 := USize.toNat_add_one_of_lt hs
    have h2 := USize.lt_iff_toNat_lt.mp hs
    rw [prefixLoop_of_lt counts m hm total s out hout hs, size_prefixLoop, size_push, h1]
    omega
  · have : ¬ s.toNat < m.toNat := fun h => hs (USize.lt_iff_toNat_lt.mpr h)
    rw [prefixLoop_of_not_lt counts m hm total s out hout hs]
    omega
termination_by m.toNat - s.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hs
  have := USize.lt_iff_toNat_lt.mp hs
  omega

/-- The prefix loop keeps the entries of `out`. -/
theorem uget_prefixLoop_of_lt (total s : USize) (out : Store μ) (hout : size out = s.toNat + 1)
    (r : Store μ) (hr : prefixLoop counts m hm total s out hout = r) (j : USize) (hj : j.toNat < size r)
    (h : j.toNat < size out) : uget r j hj = uget out j h := by
  by_cases hs : s < m
  · rw [prefixLoop_of_lt counts m hm total s out hout hs] at hr
    rw [uget_prefixLoop_of_lt _ _ _ _ r hr j hj (by rw [size_push]; omega), uget_push]
    simp only [h, ↓reduceDIte]
  · rw [prefixLoop_of_not_lt counts m hm total s out hout hs] at hr
    subst hr
    rfl
termination_by m.toNat - s.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hs
  have := USize.lt_iff_toNat_lt.mp hs
  omega

/-- A `USize` is the `USize` of its value. -/
private theorem toUSize_toNat (u : USize) : u.toNat.toUSize = u :=
  USize.toNat_inj.mp (USize.toNat_toUSize_of_lt _ u.toNat_lt_size)

/-- The new position `size out + t` of the prefix loop from `s` holds the running total plus the
counters `s ≤ s' ≤ s + t`: `C s'` is the value of the counter `s'` (`hC`), and the totals stay at most
`B < USize.size` (`hB`, `htot`), where `μ` holds the values (`hμ`). -/
theorem toNat_uget_prefixLoop_of_le (C : Nat → Nat)
    (hC : ∀ (i : Nat) (hi : i < m.toNat), (counts.get i (by omega)).toNat = C i) (B : Nat)
    (hB : B < USize.size) (hμ : ∀ v, v < B + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (total s : USize) (out : Store μ) (hout : size out = s.toNat + 1) (hs : s.toNat ≤ m.toNat)
    (htot : total.toNat + ∑ i ∈ Finset.Ico s.toNat m.toNat, C i ≤ B) (r : Store μ)
    (hr : prefixLoop counts m hm total s out hout = r) (j : USize) (hj : j.toNat < size r)
    (h : size out ≤ j.toNat) :
    toNat (uget r j hj) = total.toNat + ∑ i ∈ Finset.Ico s.toNat (s.toNat + (j.toNat - size out) + 1), C i := by
  have hsize := size_prefixLoop counts m hm total s out hout
  rw [hr] at hsize
  by_cases hsm : s < m
  · have hs1 := USize.lt_iff_toNat_lt.mp hsm
    have hadd := USize.toNat_add_one_of_lt hsm
    have hsc : s.toNat < counts.size := Nat.lt_of_lt_of_le hs1 hm
    have hsplit : ∑ i ∈ Finset.Ico s.toNat m.toNat, C i =
        C s.toNat + ∑ i ∈ Finset.Ico (s.toNat + 1) m.toNat, C i :=
      Finset.sum_eq_sum_Ico_succ_bot hs1 C
    have hc : ((counts.uget s hsc).toUSize).toNat = C s.toNat := by
      rw [UInt64.toNat_toUSize, Buffer.uget_eq_get, hC s.toNat hs1]
      have : C s.toNat < USize.size := by omega
      exact Nat.mod_eq_of_lt this
    have htotal : (total + (counts.uget s hsc).toUSize).toNat = total.toNat + C s.toNat := by
      rw [USize.toNat_add_of_lt_size (by rw [hc]; omega), hc]
    rw [prefixLoop_of_lt counts m hm total s out hout hsm] at hr
    by_cases hjo : j.toNat = size out
    · rw [uget_prefixLoop_of_lt _ _ _ _ _ _ _ r hr j hj (by rw [size_push]; omega), uget_push]
      simp only [show ¬ j.toNat < size out by omega, ↓reduceDIte]
      have hv := hμ (total + (counts.uget s hsc).toUSize).toNat (by rw [htotal]; omega)
      rw [toUSize_toNat] at hv
      rw [hv, htotal, hjo, Nat.sub_self, Nat.add_zero, Finset.sum_Ico_succ_top (Nat.le_refl _), Finset.Ico_self,
        Finset.sum_empty, Nat.zero_add]
    · have := toNat_uget_prefixLoop_of_le C hC B hB hμ _ (s + 1) _ _ (by omega)
        (by rw [htotal, hadd]; omega) r hr j hj (by rw [size_push]; omega)
      rw [this, htotal, hadd, size_push, Finset.sum_eq_sum_Ico_succ_bot (show s.toNat < s.toNat +
        (j.toNat - size out) + 1 by omega) C]
      have e : s.toNat + 1 + (j.toNat - (size out + 1)) + 1 = s.toNat + (j.toNat - size out) + 1 := by
        omega
      rw [e]
      omega
  · have : ¬ s.toNat < m.toNat := fun h => hsm (USize.lt_iff_toNat_lt.mpr h)
    omega
termination_by m.toNat - s.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hsm
  have := USize.lt_iff_toNat_lt.mp hsm
  omega

end Prefix

/-! ### The kernel -/

/-- The numbers of positions with the key `i`, `i < t`, add up to the number of positions with a key
below `t`. -/
theorem sum_card_filter_eq_card_filter_lt {n : Nat} (f : Fin n → Nat) (t : Nat) :
    ∑ i ∈ Finset.range t, (Finset.univ.filter fun k => f k = i).card =
      (Finset.univ.filter fun k => f k < t).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.range t)
    (fun k hk => by simpa using hk)]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  ext k
  simp only [Finset.mem_range] at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro e; exact ⟨by omega, e⟩
  · exact fun h => h.2

/-- On the store of the keys `keys`, all below `nBuckets`, a result of `countOffsetsKernel` is the count of
the keys below each segment: entry `s` is the number of positions `k` with `keys[k] < s`, the body of
`countOffsetsFormula`. `μ` holds the values up to `n` (`hμ`: `toNat_ofNatUSize_uint32` for
`n + 1 ≤ 2 ^ 31`, `toNat_ofNatUSize_uint64_of_le` for `n + 1 ≤ USize.size`, and
`fun v _ => toNat_ofNatUSize_nat v _` at `Nat`, in `Storage/IndexInteger.lean`). -/
theorem countOffsetsKernel_eq (μ : Type) [IndexInteger μ] {n : Nat} (keys : IndexArray n)
    (sk : Store ι) (hk : size sk = n) (hlk : Quot.mk _ (wrap sk hk) = keys) (nBuckets : Nat)
    (h : keys.Bounded nBuckets) (hμ : ∀ v, v < n + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    {r : IndexArray.Storage (nBuckets + 1)} (hr : countOffsetsKernel μ sk hk nBuckets = some r) :
    (Quot.mk _ r : IndexArray (nBuckets + 1)) =
      IndexArray.ofFn (n + 1) (fun s => (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card)
        (fun _ => Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))) := by
  unfold countOffsetsKernel at hr
  split at hr
  · rename_i hfit
    dsimp only at hr
    split at hr
    · rename_i hsize
      obtain rfl := Option.some.inj hr
      refine Quot.sound fun i => ?_
      rw [IndexArray.Storage.get_ofFn,
        get_wrap_eq_toNat_uget_of_lt _ hsize i (by have := i.2; have := hfit.1; omega)]
      have hn := hfit.2
      have hnu : n.toUSize.toNat = n := USize.toNat_toUSize_of_lt _ hn
      have hsu : nBuckets.toUSize.toNat = nBuckets := USize.toNat_toUSize_of_lt _ hfit.1
      have hiu : i.1.toUSize.toNat = i.1 :=
        USize.toNat_toUSize_of_lt _ (by have := i.2; have := hfit.1; omega)
      have hn' : n.toUSize.toNat ≤ size sk := by rw [hnu, hk]
      set cl := countLoop sk n.toUSize hn' nBuckets nBuckets.toUSize hsu (Buffer.replicate nBuckets 0)
        (Buffer.size_replicate _ _) 0 with hcl
      have hm' : nBuckets.toUSize.toNat ≤ cl.1.size := by rw [hsu, cl.2]
      -- the keys of the store are those of `keys`
      have hkey : ∀ (j : Nat) (hj : j < n) (hj' : j.toUSize.toNat < size sk),
          toNat (uget sk j.toUSize hj') = keys[(⟨j, hj⟩ : Fin n)] := by
        intro j hj hj'
        rw [toNat_uget_eq_entry hlk j.toUSize hj']
        congr 1
        exact Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans hj hn))
      have hkeys : ∀ (j : USize) (hj : j.toNat < size sk), j.toNat < n.toUSize.toNat →
          toNat (uget sk j hj) < nBuckets := by
        intro j hj _
        rw [toNat_uget_eq_entry hlk j hj]
        exact h _
      -- the counter `s` is the number of keys `s`
      let C : Nat → Nat := fun s => (Finset.univ.filter fun k : Fin n => keys[k] = s).card
      have hC : ∀ (s : Nat) (hs : s < nBuckets.toUSize.toNat),
          (cl.1.get s (by rw [cl.2]; omega)).toNat = C s := by
        intro s hs
        rw [hcl, toNat_get_countLoop sk n.toUSize hn' nBuckets nBuckets.toUSize hsu hkeys s (by omega)]
        refine Finset.card_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [← hkey j.1 (by omega)]
          exact hj
        · intro j _ j' _ e
          exact Fin.ext (by simpa using congrArg Fin.val e)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hkey j.1 j.2]
          exact hj
      have hsum : ∀ t, ∑ i ∈ Finset.Ico 0 t, C i = (Finset.univ.filter fun k : Fin n => keys[k] < t).card :=
        fun t => by rw [← Finset.range_eq_Ico]; exact sum_card_filter_eq_card_filter_lt _ t
      have htot : (0 : USize).toNat + ∑ i ∈ Finset.Ico (0 : USize).toNat nBuckets.toUSize.toNat, C i ≤ n := by
        rw [USize.toNat_zero, hsu, hsum, Nat.zero_add]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hsize0 : size (push (emptyWithCapacity (ι := μ) (nBuckets + 1)) (ofNatUSize 0 0)) = 1 := by
        rw [size_push, size_emptyWithCapacity]
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hi0
      · rw [uget_prefixLoop_of_lt cl.1 nBuckets.toUSize hm' 0 0 _ _ _ rfl _ _ (by rw [hsize0, hiu]; omega),
          uget_push]
        simp only [size_emptyWithCapacity, Nat.not_lt_zero, ↓reduceDIte]
        rw [hi0]
        have h0 := hμ 0 (Nat.succ_pos _)
        have e0 : (0 : Nat).toUSize = 0 := rfl
        rw [e0] at h0
        rw [h0]
        simp
      · rw [toNat_uget_prefixLoop_of_le cl.1 nBuckets.toUSize hm' C hC n hn hμ 0 0 _ _ (Nat.zero_le _) htot _ rfl
          _ _ (by rw [hsize0, hiu]; omega), hsize0, hiu, USize.toNat_zero, Nat.zero_add,
          show 0 + (i.1 - 1) + 1 = i.1 by omega, hsum]
    · exact absurd hr (by simp)
  · exact absurd hr (by simp)

end Tensor.Internal

end NumLean
