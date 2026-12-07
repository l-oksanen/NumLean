/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Exact
public import NumLean.Rounding.Internal.IEEE.ExactOps
public import NumLean.Rounding.Internal.IEEE.Fma
public import NumLean.Mathlib.Rounding.ErrorFreeGrid
public import NumLean.Mathlib.Rounding.Nonoverlapping
@[expose] public section

/-!
# Proofs of the exactness of the error-free transformations

The proofs of the exactness statements of `NumLean/Rounding/ErrorFree.lean` (Fast2Sum, TwoSum,
TwoProduct, magic-number rounding), each stated with the definition of that file unfolded, so that
the tier-1 theorem is this one by definitional equality. They work in the pure-ℝ grid vocabulary
(`NumLean/Mathlib/Rounding/ErrorFreeGrid.lean`), transported by the bridge of `Grid.lean`.
-/

open NumLean.IEEEBinary

namespace NumLean.Internal.IEEEBinary

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The proof of `IEEEBinary.fastTwoSum_spec_of_exponent_le`, with `fastTwoSum` unfolded. -/
theorem fastTwoSum_spec_of_exponent_le {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hexp : toReal a = 0 ∨ ∃ E : ℤ, (2 : ℝ) ^ E ≤ |toReal a| ∧ |toReal b| < 2 ^ (E + 1))
    (hover : |toReal a + toReal b| ≤ maxFinite F) :
    let s := a + b
    let z := s - a
    let t := b - z
    let u := unitRoundoff F
    ROps.IsFinite s ∧ ROps.IsFinite t ∧ toReal s + toReal t = toReal a + toReal b ∧
      |toReal t| ≤ u * |toReal s| := by
  intro s z t u
  have hp := one_le_precision F
  have hga := isBinaryFloat_toReal a
  have hgb := isBinaryFloat_toReal b
  have hs : ROps.IsFinite (a + b) := isFinite_add_of_abs_le ha hb hover
  have hn := isNearestFloat_add hs
  -- `z = s - a` is exact
  have hz' : Rounding.IsBinaryFloat (precision F) (emin F) (toReal (a + b) - toReal a) ∧
      |toReal (a + b) - toReal a| ≤ maxFinite F := by
    rcases hexp with h0 | ⟨E, hE, hbE⟩
    · have hr := hn.eq_of_isBinaryFloat (by rw [h0, zero_add]; exact hgb)
      rw [hr, h0, zero_add, sub_zero]
      exact ⟨hgb, abs_toReal_le_maxFinite b⟩
    · obtain ⟨h1, h2⟩ := hn.isBinaryFloat_sub_of_exponent_le hp hga hgb hE hbE
      exact ⟨h1, h2.trans (max_le (max_le (abs_toReal_le_maxFinite a) (abs_toReal_le_maxFinite b))
        (abs_toReal_le_maxFinite (a + b)))⟩
  obtain ⟨hz, hzv⟩ : ROps.IsFinite (a + b - a) ∧
      toReal (a + b - a) = toReal (a + b) - toReal a :=
    toReal_sub_of_isBinaryFloat hs ha hz'.1 hz'.2
  -- `t = b - z` is exact, it is the error of `s`
  have he := hn.isBinaryFloat_add_sub hp hga hgb
  have hmin := hn.abs_sub_add_le_min hga hgb
  have hbt : toReal b - (toReal (a + b) - toReal a) = toReal a + toReal b - toReal (a + b) := by
    ring
  obtain ⟨ht, htv⟩ : ROps.IsFinite (b - (a + b - a)) ∧
      toReal (b - (a + b - a)) = toReal b - toReal (a + b - a) := by
    refine toReal_sub_of_isBinaryFloat hb hz ?_ ?_
    · rw [hzv, hbt]; exact he
    · rw [hzv, hbt, abs_sub_comm]
      exact (hmin.trans (min_le_right _ _)).trans (abs_toReal_le_maxFinite b)
  refine ⟨hs, ht, ?_, ?_⟩
  · show toReal (a + b) + toReal (b - (a + b - a)) = _
    rw [htv, hzv]; ring
  · show |toReal (b - (a + b - a))| ≤ unitRoundoff F * |toReal (a + b)|
    rw [htv, hzv, hbt, unitRoundoff_eq_zpow, ← abs_neg, neg_sub]
    exact hn.abs_sub_add_le hp hga hgb

/-- The proof of `IEEEBinary.fastTwoSum_spec`, with `fastTwoSum` unfolded. -/
theorem fastTwoSum_spec {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hord : |toReal b| ≤ |toReal a|) (hover : |toReal a + toReal b| ≤ maxFinite F) :
    let s := a + b
    let z := s - a
    let t := b - z
    let u := unitRoundoff F
    ROps.IsFinite s ∧ ROps.IsFinite t ∧ toReal s + toReal t = toReal a + toReal b ∧
      |toReal t| ≤ u * |toReal s| := by
  refine fastTwoSum_spec_of_exponent_le ha hb ?_ hover
  by_cases h0 : toReal a = 0
  · exact Or.inl h0
  · obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow (abs_pos.2 h0) (by norm_num : (1 : ℝ) < 2)
    exact Or.inr ⟨E, hE1, hord.trans_lt hE2⟩

/-- The proof of `IEEEBinary.twoSum_spec`, with `twoSum` unfolded. -/
theorem twoSum_spec {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hA : 2 * |toReal a| ≤ maxFinite F) (hB : 2 * |toReal b| ≤ maxFinite F) :
    let s := a + b
    let a' := s - b
    let b' := s - a'
    let t := (a - a') + (b - b')
    let u := unitRoundoff F
    ROps.IsFinite s ∧ ROps.IsFinite t ∧ toReal s + toReal t = toReal a + toReal b ∧
      |toReal t| ≤ u * |toReal s| := by
  intro s a' b' t u
  have hp := one_le_precision F
  have hga := isBinaryFloat_toReal a
  have hgb := isBinaryFloat_toReal b
  have hAB : |toReal a + toReal b| ≤ maxFinite F := by
    refine (abs_add_le _ _).trans ?_; linarith
  -- `s = a + b`, the error `e = a + b - s`
  have hs : ROps.IsFinite (a + b) := isFinite_add_of_abs_le ha hb hAB
  have hn := isNearestFloat_add hs
  have he := hn.isBinaryFloat_add_sub hp hga hgb
  have hmin := hn.abs_sub_add_le_min hga hgb
  have hmA : |toReal (a + b) - (toReal a + toReal b)| ≤ |toReal a| :=
    hmin.trans (min_le_left _ _)
  have hmB : |toReal (a + b) - (toReal a + toReal b)| ≤ |toReal b| :=
    hmin.trans (min_le_right _ _)
  -- `a' = s - b`, the second rounding
  have ha'f : ROps.IsFinite (a + b - b) := by
    refine isFinite_sub_of_abs_le hs hb ?_
    have : toReal (a + b) - toReal b = toReal a - (toReal a + toReal b - toReal (a + b)) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm] at hmA
    linarith
  have hn' := isNearestFloat_sub ha'f
  have hn'' : Rounding.IsNearestFloat (precision F) (emin F) (toReal (a + b) + -toReal b)
      (toReal (a + b - b)) := by rwa [← sub_eq_add_neg]
  have hε := hn''.abs_sub_add_le_min (isBinaryFloat_toReal (a + b)) hgb.neg
  rw [abs_neg] at hε
  have hεB : |toReal (a + b - b) - (toReal (a + b) - toReal b)| ≤ |toReal b| := by
    have := hε.trans (min_le_right _ _)
    rwa [← sub_eq_add_neg] at this
  have hεf := hn''.isBinaryFloat_add_sub hp (isBinaryFloat_toReal (a + b)) hgb.neg
  -- `b' = s - a'` is exact
  have hb'grid := hn.isBinaryFloat_sub_sub hga hgb hn'
  obtain ⟨hb'f, hb'v⟩ : ROps.IsFinite (a + b - (a + b - b)) ∧
      toReal (a + b - (a + b - b)) = toReal (a + b) - toReal (a + b - b) := by
    refine toReal_sub_of_isBinaryFloat hs ha'f hb'grid ?_
    have : toReal (a + b) - toReal (a + b - b) =
        toReal b - (toReal (a + b - b) - (toReal (a + b) - toReal b)) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  -- `a - a'` is exact
  have hdagrid := hn.isBinaryFloat_sub_sub_sub hp hga hgb hn'
  obtain ⟨hdaf, hdav⟩ : ROps.IsFinite (a - (a + b - b)) ∧
      toReal (a - (a + b - b)) = toReal a - toReal (a + b - b) := by
    refine toReal_sub_of_isBinaryFloat ha ha'f hdagrid ?_
    have : toReal a - toReal (a + b - b) =
        (toReal a + toReal b - toReal (a + b)) -
          (toReal (a + b - b) - (toReal (a + b) - toReal b)) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm] at hmA hmB
    rw [abs_sub_comm] at hmB
    linarith
  -- `b - b'` is exact, it is the second rounding error
  obtain ⟨hdbf, hdbv⟩ : ROps.IsFinite (b - (a + b - (a + b - b))) ∧
      toReal (b - (a + b - (a + b - b))) = toReal b - toReal (a + b - (a + b - b)) := by
    refine toReal_sub_of_isBinaryFloat hb hb'f ?_ ?_
    · rw [hb'v]
      have : toReal b - (toReal (a + b) - toReal (a + b - b)) =
          -(toReal (a + b) + -toReal b - toReal (a + b - b)) := by ring
      rw [this]
      exact hεf.neg
    · rw [hb'v]
      have : toReal b - (toReal (a + b) - toReal (a + b - b)) =
          toReal (a + b - b) - (toReal (a + b) - toReal b) := by ring
      rw [this]
      exact hεB.trans (abs_toReal_le_maxFinite b)
  -- the final sum is the error `e`
  have hsum : toReal (a - (a + b - b)) + toReal (b - (a + b - (a + b - b))) =
      toReal a + toReal b - toReal (a + b) := by
    rw [hdav, hdbv, hb'v]; ring
  obtain ⟨htf, htv⟩ : ROps.IsFinite ((a - (a + b - b)) + (b - (a + b - (a + b - b)))) ∧
      toReal ((a - (a + b - b)) + (b - (a + b - (a + b - b)))) =
        toReal (a - (a + b - b)) + toReal (b - (a + b - (a + b - b))) := by
    refine toReal_add_of_isBinaryFloat hdaf hdbf ?_ ?_
    · rw [hsum]; exact he
    · rw [hsum, abs_sub_comm]
      exact hmA.trans (abs_toReal_le_maxFinite a)
  refine ⟨hs, htf, ?_, ?_⟩
  · show toReal (a + b) + toReal ((a - (a + b - b)) + (b - (a + b - (a + b - b)))) = _
    rw [htv, hsum]; ring
  · show |toReal ((a - (a + b - b)) + (b - (a + b - (a + b - b))))| ≤
      unitRoundoff F * |toReal (a + b)|
    rw [htv, hsum, unitRoundoff_eq_zpow, ← abs_neg, neg_sub]
    exact hn.abs_sub_add_le hp hga hgb

/-- The proof of `IEEEBinary.twoProd_spec`, with `twoProd` unfolded. -/
theorem twoProd_spec {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hover : |toReal a * toReal b| ≤ maxFinite F)
    (hunder : toReal a * toReal b = 0 ∨
      2 ^ (emin F + 2 * (precision F : ℤ) - 1) ≤ |toReal a * toReal b|) :
    let p := a * b
    let e := ROps.fma a b (-p)
    let u := unitRoundoff F
    ROps.IsFinite p ∧ ROps.IsFinite e ∧ toReal p + toReal e = toReal a * toReal b ∧
      |toReal e| ≤ u * |toReal p| := by
  intro p e u
  have hp := one_le_precision F
  have hga := isBinaryFloat_toReal a
  have hgb := isBinaryFloat_toReal b
  have hpf : ROps.IsFinite (a * b) := isFinite_mul_of_abs_le ha hb hover
  have hn := isNearestFloat_mul hpf
  -- the error `a b - p` is a float, and `|p - a b| ≤ u |p|`
  obtain ⟨hgrid, hrel⟩ : Rounding.IsBinaryFloat (precision F) (emin F)
        (toReal a * toReal b - toReal (a * b)) ∧
      |toReal (a * b) - toReal a * toReal b| ≤ 2 ^ (-(precision F : ℤ)) * |toReal (a * b)| := by
    rcases hunder with h0 | h1
    · have h0' : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a * toReal b) := by
        rw [h0]; exact Rounding.isBinaryFloat_zero
      rw [hn.eq_of_isBinaryFloat h0', sub_self, abs_zero]
      exact ⟨Rounding.isBinaryFloat_zero, by positivity⟩
    · exact hn.isBinaryFloat_mul_sub hp hga hgb h1
  have hnegf : ROps.IsFinite (-(a * b)) := isFinite_neg.2 hpf
  have hnegv : toReal (-(a * b)) = -toReal (a * b) := toReal_neg hpf
  have habs : |toReal a * toReal b - toReal (a * b)| ≤ |toReal a * toReal b| := by
    have := hn.2 0 Rounding.isBinaryFloat_zero
    rw [abs_sub_comm] at this
    simpa [abs_sub_comm] using this
  obtain ⟨hef, hev⟩ := toReal_fma_of_isBinaryFloat ha hb hnegf
    (by rw [hnegv, ← sub_eq_add_neg]; exact hgrid)
    (by rw [hnegv, ← sub_eq_add_neg]; exact habs.trans hover)
  refine ⟨hpf, hef, ?_, ?_⟩
  · show toReal (a * b) + toReal (ROps.fma a b (-(a * b))) = _
    rw [hev, hnegv]; ring
  · show |toReal (ROps.fma a b (-(a * b)))| ≤ unitRoundoff F * |toReal (a * b)|
    rw [hev, hnegv, unitRoundoff_eq_zpow, ← sub_eq_add_neg, abs_sub_comm]
    exact hrel

/-- The proof of `IEEEBinary.roundToIntMagic_spec`, with `roundToIntMagic` and `magicConstant`
unfolded. -/
theorem roundToIntMagic_spec {x : F} (hx : ROps.IsFinite x) (h2p : TwoPowInRange F (precision F))
    (hrange : |toReal x| ≤ 2 ^ ((precision F : ℤ) - 2)) :
    let c := twoPow F ((precision F : ℤ) - 1) + twoPow F ((precision F : ℤ) - 2)
    let r := (x + c) - c
    ROps.IsFinite r ∧ ∃ n : ℤ, toReal r = n ∧
      |(n : ℝ)| ≤ 2 ^ ((precision F : ℤ) - 2) ∧
      ∀ m : ℤ, |(n : ℝ) - toReal x| ≤ |(m : ℝ) - toReal x| := by
  intro c r
  have hpk := two_le_precision F
  obtain ⟨k, hk⟩ : ∃ k : ℕ, precision F = k + 2 := ⟨precision F - 2, by omega⟩
  have hP : (precision F : ℤ) = k + 2 := by rw [hk]; push_cast; ring
  have hem : emin F < 0 := Float.Model.Format.minExponent_neg (format F)
  obtain ⟨h2p1, h2p2⟩ := h2p
  have hr2k : (2 : ℝ) ^ ((precision F : ℤ) - 2) = 2 ^ k := by
    rw [hP, show (k : ℤ) + 2 - 2 = ((k : ℕ) : ℤ) by ring, zpow_natCast]
  rw [hr2k] at hrange
  -- the two powers of two and their sum `c`
  have hin1 : TwoPowInRange F ((precision F : ℤ) - 1) := ⟨by omega, by omega⟩
  have hin2 : TwoPowInRange F ((precision F : ℤ) - 2) := ⟨by omega, by omega⟩
  have hv1 : toReal (twoPow F ((precision F : ℤ) - 1)) = 2 * 2 ^ k := by
    rw [toReal_twoPow hin1, show (precision F : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by rw [hP]; push_cast; ring,
      zpow_natCast]; ring
  have hv2 : toReal (twoPow F ((precision F : ℤ) - 2)) = 2 ^ k := by
    rw [toReal_twoPow hin2, show (precision F : ℤ) - 2 = ((k : ℕ) : ℤ) by rw [hP]; ring,
      zpow_natCast]
  have hq : (0 : ℝ) < 2 ^ k := by positivity
  -- `2^(p)` does not overflow
  have hmf : (2 : ℝ) ^ (k + 2) ≤ maxFinite F := by
    have hme : (2 : ℝ) ≤ 2 ^ (format F).maxExponent := by
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ 2 ^ (format F).maxExponent := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hk4 : (4 : ℝ) ≤ 2 ^ (k + 2) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    show _ ≤ (2 ^ (format F).mantissaBits - 1) * 2 ^ (format F).maxExponent
    have : (format F).mantissaBits = k + 2 := hk
    rw [this]
    nlinarith
  have hcfin : ROps.IsFinite (c) ∧
      toReal (c) = 3 * 2 ^ k := by
    have hy : Rounding.IsBinaryFloat (precision F) (emin F)
        (toReal (twoPow F ((precision F : ℤ) - 1)) + toReal (twoPow F ((precision F : ℤ) - 2))) := by
      rw [hv1, hv2, show 2 * (2 : ℝ) ^ k + 2 ^ k = ((3 : ℤ) : ℝ) * 2 ^ (k : ℤ) by
        push_cast; rw [zpow_natCast]; ring]
      refine Rounding.isBinaryFloat_int_mul_two_zpow ?_ (by omega)
      rw [hk]
      have : (3 : ℤ) < 2 ^ (k + 2) := by
        have : (2 : ℤ) ^ (k + 2) = 4 * 2 ^ k := by ring
        have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        omega
      simpa using this
    have := toReal_add_of_isBinaryFloat (isFinite_twoPow hin1) (isFinite_twoPow hin2) hy (by
      rw [hv1, hv2]
      have : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
      rw [abs_of_nonneg (by positivity)]
      linarith)
    rw [hv1, hv2] at this
    have hc : c = twoPow F ((precision F : ℤ) - 1) + twoPow F ((precision F : ℤ) - 2) :=
      rfl
    exact ⟨hc ▸ this.1, by rw [hc, this.2]; ring⟩
  obtain ⟨hcf, hcv⟩ := hcfin
  -- `s = x + c` rounds to an integer
  have hxb := abs_le.1 hrange
  have hsf : ROps.IsFinite (x + c) := by
    refine isFinite_add_of_abs_le hx hcf ?_
    rw [hcv, abs_of_nonneg (by linarith)]
    have : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
    linarith
  have hn := isNearestFloat_add hsf
  rw [hcv] at hn
  rw [hk] at hn
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := hn.magic_round (le_of_lt hem) hrange
  -- `s - c` is exact (Sterbenz)
  have hst := sterbenz hsf hcf (by rw [hcv]; linarith [pow_succ (2 : ℝ) k]) (by
    rw [hcv]; have : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
    linarith)
  refine ⟨hst.1, n, ?_, ?_, hn5⟩
  · show toReal (x + c - c) = n
    rw [hst.2, hcv, hn1]
  · rw [hP, show (k : ℤ) + 2 - 2 = ((k : ℕ) : ℤ) by ring, zpow_natCast]; exact hn2

end NumLean.Internal.IEEEBinary
