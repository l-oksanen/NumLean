module

public import NumLean.Data.Scalars.DoubleDouble.Basic
public import NumLean.Mathlib.Rounding.DoubleWord
@[expose] public section

/-!
# Double-double addition

`DoubleDouble.add x y` is the accurate `AccurateDWPlusDW` of Joldes–Muller–Popescu 2017
(Algorithm 6), not the sloppy variant (which has no relative bound when the high parts cancel).
With `x = ⟨a, α⟩`, `y = ⟨b, β⟩`:

* `(sh, sl) = twoSum a b`, `(th, tl) = twoSum α β` (the sums of the high and of the low parts and
  their rounding errors),
* `c = sl + th`, `(vh, vl) = fastTwoSum sh c`,
* `w = tl + vl`, and the result is `normalize ⟨vh, w⟩` (Fast2Sum).

**Bound** (`add_spec`). For normalized `x`, `y`, with `u = unitRoundoff F` and `3 ≤ p`, the result
is normalized and `|z - (x + y)| ≤ 5 u² / (1 - 4 u) · |x + y|`. The hypotheses are on the exact
values (plan rule 3):

* no overflow, `hover : 2 (|a| + |b|) ≤ maxFinite F` (the intermediate values are at most
  `2 (|a| + |b|)` in magnitude, and TwoSum needs `2 |a|, 2 |b| ≤ maxFinite F`);
* **no underflow hypothesis**: additions are exact in the subnormal range, and the analysis uses
  only the standard model of an addition (`add_error_le`, valid with subnormals), TwoSum, Fast2Sum
  (also under the exponent condition, `fastTwoSum_spec_of_exponent_le`) and grid exactness
  (Sterbenz, the half spacing of a low part, lattices).

The proof has two cases (the pure-ℝ analysis is in `NumLean/Mathlib/Rounding/DoubleWord.lean`):

* `add_spec_of_not_isBinaryFloat`, the sum of the high parts rounds: Sterbenz excludes opposite
  signs with `|b| / 2 ≤ |a| ≤ 2 |b|`, so `|a| + |b| ≤ 3 |a + b|`; the result is `S + ε₁ + ε₂` with
  `S` the exact sum and `ε₁`, `ε₂` the roundings of `c` and `w`, and
  `|ε₁| + |ε₂| ≤ u² |S| (1 + (4 + 6 u + 7 u² + 3 u³) / (1 - 3 u)) ≤ 5 u² / (1 - 4 u) |S|`.
* `add_spec_of_isBinaryFloat`, the sum of the high parts is exact: `sh = a + b`, `sl = 0`, `c = th`.
  Without cancellation in `sh + th` (`|th| ≤ |sh + th|`) the only error is the rounding of `w`,
  at most `2 u² / (1 - u) |S|`. Otherwise `|sh| < 2 |th|`, so `a`, `b` are within a factor 2 of
  each other and `sh` lies on the lattice of their binade; both Fast2Sums are exact under the
  exponent condition, `sh + th` is a float, and the result is exact.

JMP 2017 prove `3 u² / (1 - 4 u)` for this algorithm (their worst case, tested in
`Tests/DoubleDouble.lean`, reaches `≈ 3 u²`); the standard-model bookkeeping here is about
`2 u²` above theirs (it does not use that the roundings of `c` and `w` partly cancel).
-/

namespace NumLean

open IEEEBinary

namespace DoubleDouble

variable {F : Type} [ROps F] [IEEEBinary F]

/-- Double-double plus double-double (JMP 2017, Algorithm 6, `AccurateDWPlusDW`). -/
@[inline] def add (x y : DoubleDouble F) : DoubleDouble F :=
  let s := twoSum x.hi y.hi
  let t := twoSum x.lo y.lo
  let c := s.2 + t.1
  let v := fastTwoSum s.1 c
  let w := t.2 + v.2
  normalize ⟨v.1, w⟩

/-- The rounding error of the sum of a TwoSum, in the standard model. -/
private theorem abs_twoSum_snd_le {a b : F} (hs : ROps.IsFinite (twoSum a b).1)
    (h : toReal (twoSum a b).1 + toReal (twoSum a b).2 = toReal a + toReal b) :
    |toReal (twoSum a b).2| ≤ unitRoundoff F * |toReal a + toReal b| := by
  have he := add_error_le (a := a) (b := b) hs
  have : toReal (twoSum a b).2 = -(toReal (a + b) - (toReal a + toReal b)) := by
    have : toReal (twoSum a b).1 = toReal (a + b) := rfl
    linarith
  rw [this, abs_neg]; exact he

/-- **`add` is accurate to `5 u² / (1 - 4 u)` when the sum of the high parts rounds.** For
normalized `x = ⟨a, α⟩`, `y = ⟨b, β⟩` with no overflow (`2 (|a| + |b|) ≤ maxFinite F`) and
`a + b` not a float, `z = x.add y` is normalized and
`|z - (x + y)| ≤ 5 u² / (1 - 4 u) · |x + y|`, for the unit roundoff `u = unitRoundoff F`; `3 ≤ p`
makes `1 - 4 u` positive and gives the preconditions of both Fast2Sums. There is no underflow
hypothesis (additions are exact with subnormals). -/
theorem add_spec_of_not_isBinaryFloat (hp : 3 ≤ precision F) {x y : DoubleDouble F}
    (hx : x.IsNormalized) (hy : y.IsNormalized)
    (hover : 2 * (|toReal x.hi| + |toReal y.hi|) ≤ maxFinite F)
    (hinex : ¬ Rounding.IsBinaryFloat (precision F) (emin F) (toReal x.hi + toReal y.hi)) :
    let z := x.add y
    let u := unitRoundoff F
    z.IsNormalized ∧
      |z.toReal - (x.toReal + y.toReal)| ≤ 5 * u ^ 2 / (1 - 4 * u) * |x.toReal + y.toReal| := by
  dsimp only
  have hu0 : 0 < unitRoundoff F := by rw [unitRoundoff_eq_zpow]; positivity
  have hu8 : unitRoundoff F ≤ 1 / 8 := by
    rw [unitRoundoff_eq_zpow]
    calc (2 : ℝ) ^ (-(precision F : ℤ)) ≤ 2 ^ (-3 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  have hB : |toReal x.hi| + |toReal y.hi| ≤ maxFinite F := by
    have := abs_nonneg (toReal x.hi); have := abs_nonneg (toReal y.hi); linarith
  have hab := (isBinaryFloat_toReal x.hi).abs_add_abs_le_of_not_isBinaryFloat_add
    (isBinaryFloat_toReal y.hi) hinex
  have hα := hx.abs_lo_le
  have hβ := hy.abs_lo_le
  -- `(sh, sl) = twoSum a b`
  obtain ⟨hshf, hslf, hs, -⟩ := twoSum_spec hx.1 hy.1
    (by have := abs_nonneg (toReal y.hi); linarith) (by have := abs_nonneg (toReal x.hi); linarith)
  have hsl := abs_twoSum_snd_le hshf hs
  -- `(th, tl) = twoSum α β`
  have hαM : 2 * |toReal x.lo| ≤ maxFinite F := by
    have := mul_le_of_le_one_left (abs_nonneg (toReal x.hi)) (by linarith : unitRoundoff F ≤ 1)
    have := abs_nonneg (toReal y.hi); linarith
  have hβM : 2 * |toReal y.lo| ≤ maxFinite F := by
    have := mul_le_of_le_one_left (abs_nonneg (toReal y.hi)) (by linarith : unitRoundoff F ≤ 1)
    have := abs_nonneg (toReal x.hi); linarith
  obtain ⟨hthf, htlf, ht, -⟩ := twoSum_spec hx.2.1 hy.2.1 hαM hβM
  have htl := abs_twoSum_snd_le hthf ht
  unfold add
  dsimp only
  set sh := (twoSum x.hi y.hi).1
  set sl := (twoSum x.hi y.hi).2
  set th := (twoSum x.lo y.lo).1
  set tl := (twoSum x.lo y.lo).2
  -- `c = sl + th`
  obtain ⟨-, -, -, hcB⟩ := Rounding.accurateDWPlusDW_bound_c hu0 hu8 hab hα hβ hsl ht htl
  have hcf : ROps.IsFinite (sl + th) := isFinite_add_of_abs_le hslf hthf (hcB.trans hB)
  have hc := add_error_le hcf
  -- `(vh, vl) = fastTwoSum sh c`
  obtain ⟨-, hord1, -, hover1⟩ :=
    Rounding.accurateDWPlusDW_bound_v hu0 hu8 hab hα hβ hs hsl ht htl hc
  obtain ⟨hvhf, hvlf, hv, -⟩ := fastTwoSum_spec hshf hcf hord1 (hover1.trans hover)
  set vh := (fastTwoSum sh (sl + th)).1
  set vl := (fastTwoSum sh (sl + th)).2
  have hvl : |toReal vl| ≤ unitRoundoff F * |toReal sh + toReal (sl + th)| := by
    have he := add_error_le (a := sh) (b := sl + th) hvhf
    have : toReal vl = -(toReal (sh + (sl + th)) - (toReal sh + toReal (sl + th))) := by
      have : toReal vh = toReal (sh + (sl + th)) := rfl
      linarith
    rw [this, abs_neg]; exact he
  -- `w = tl + vl`
  have hwB := Rounding.accurateDWPlusDW_bound_tl_vl hu0 hu8 hab hα hβ hs hsl ht htl hc hvl
  have hwf : ROps.IsFinite (tl + vl) := isFinite_add_of_abs_le htlf hvlf (hwB.trans hB)
  have hw := add_error_le hwf
  obtain ⟨hord2, hover2, herr⟩ :=
    Rounding.accurateDWPlusDW_bound_w hu0 hu8 hab hα hβ hs hsl ht htl hc hv hvl hw
  obtain ⟨hn, hval⟩ := normalize_spec (x := ⟨vh, tl + vl⟩) hvhf hwf hord2 (hover2.trans hover)
  refine ⟨hn, ?_⟩
  rw [hval]
  have hxy : x.toReal + y.toReal = toReal x.hi + toReal y.hi + toReal x.lo + toReal y.lo := by
    show toReal x.hi + toReal x.lo + (toReal y.hi + toReal y.lo) = _
    ring
  rw [hxy]
  exact herr

/-- **`add` is accurate to `5 u² / (1 - 4 u)` when the sum of the high parts is exact.** The
hypotheses of `add_spec_of_not_isBinaryFloat`, with `a + b` a float. Then `sh = a + b`, `sl = 0`
and `c = th`. Without cancellation in `sh + th` the only error is the rounding of `w`
(`2 u² / (1 - u)`); with cancellation (`|sh + th| < |th|`, so `a`, `b` within a factor 2 of each
other) both Fast2Sums are exact under the exponent condition and the result is exact. -/
theorem add_spec_of_isBinaryFloat (hp : 3 ≤ precision F) {x y : DoubleDouble F}
    (hx : x.IsNormalized) (hy : y.IsNormalized)
    (hover : 2 * (|toReal x.hi| + |toReal y.hi|) ≤ maxFinite F)
    (hex : Rounding.IsBinaryFloat (precision F) (emin F) (toReal x.hi + toReal y.hi)) :
    let z := x.add y
    let u := unitRoundoff F
    z.IsNormalized ∧
      |z.toReal - (x.toReal + y.toReal)| ≤ 5 * u ^ 2 / (1 - 4 * u) * |x.toReal + y.toReal| := by
  dsimp only
  have hp1 : 1 ≤ precision F := by omega
  have hu0 : 0 < unitRoundoff F := by rw [unitRoundoff_eq_zpow]; positivity
  have hu8 : unitRoundoff F ≤ 1 / 8 := by
    rw [unitRoundoff_eq_zpow]
    calc (2 : ℝ) ^ (-(precision F : ℤ)) ≤ 2 ^ (-3 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  have hmax := maxFinite_nonneg (F := F)
  have hxa := abs_nonneg (toReal x.hi)
  have hyb := abs_nonneg (toReal y.hi)
  have hB : |toReal x.hi| + |toReal y.hi| ≤ maxFinite F := by linarith
  have hα := hx.abs_lo_le
  have hβ := hy.abs_lo_le
  have hα8 : |toReal x.lo| ≤ 1 / 8 * |toReal x.hi| :=
    hα.trans (mul_le_mul_of_nonneg_right hu8 hxa)
  have hβ8 : |toReal y.lo| ≤ 1 / 8 * |toReal y.hi| :=
    hβ.trans (mul_le_mul_of_nonneg_right hu8 hyb)
  -- `(sh, sl) = twoSum a b`, exact: `sh = a + b`, `sl = 0`
  obtain ⟨hshf, hslf, hs, -⟩ := twoSum_spec hx.1 hy.1 (by linarith) (by linarith)
  have hshv : toReal (twoSum x.hi y.hi).1 = toReal x.hi + toReal y.hi :=
    (toReal_add_of_isBinaryFloat hx.1 hy.1 hex ((abs_add_le _ _).trans hB)).2
  have hslv : toReal (twoSum x.hi y.hi).2 = 0 := by linarith
  -- `(th, tl) = twoSum α β`
  obtain ⟨hthf, htlf, ht, htl⟩ := twoSum_spec hx.2.1 hy.2.1 (by linarith) (by linarith)
  unfold add
  dsimp only
  set sh := (twoSum x.hi y.hi).1
  set sl := (twoSum x.hi y.hi).2
  set th := (twoSum x.lo y.lo).1
  set tl := (twoSum x.lo y.lo).2
  have hαβ := abs_add_le (toReal x.lo) (toReal y.lo)
  have hth7 : 7 / 8 * |toReal th| ≤ |toReal x.lo + toReal y.lo| := by
    have : |toReal th| ≤ |toReal x.lo + toReal y.lo| + |toReal tl| := by
      calc |toReal th| = |(toReal x.lo + toReal y.lo) - toReal tl| := by rw [← ht]; ring_nf
        _ ≤ _ := abs_sub _ _
    have := mul_le_mul_of_nonneg_right hu8 (abs_nonneg (toReal th))
    linarith
  have hthB : |toReal th| ≤ 1 / 7 * (|toReal x.hi| + |toReal y.hi|) := by linarith
  have htl' : |toReal tl| ≤ 1 / 8 * |toReal th| :=
    htl.trans (mul_le_mul_of_nonneg_right hu8 (abs_nonneg _))
  -- `c = sl + th` is `th`
  obtain ⟨hcf, hcv⟩ := toReal_add_of_isBinaryFloat hslf hthf
    (by rw [hslv, zero_add]; exact isBinaryFloat_toReal th)
    (by rw [hslv, zero_add]; linarith)
  rw [hslv, zero_add] at hcv
  have hshB : |toReal sh| ≤ |toReal x.hi| + |toReal y.hi| := by rw [hshv]; exact abs_add_le _ _
  -- the lattice when `sh` and `th` cancel
  have hlat : |toReal sh| < 2 * |toReal th| → ∃ t : ℤ, emin F ≤ t ∧
      (∃ K : ℤ, toReal sh = K * 2 ^ t) ∧ |toReal th| < 2 ^ (t + 1) := fun h => by
    rw [hshv] at h ⊢
    rw [unitRoundoff_eq_zpow] at hα hβ
    exact Rounding.accurateDWPlusDW_lattice hp (isBinaryFloat_toReal _) (isBinaryFloat_toReal _)
      (isBinaryFloat_toReal _) (isBinaryFloat_toReal _) hx.2.2 hy.2.2 hα hβ hth7 h
  -- `(vh, vl) = fastTwoSum sh c` is exact
  have hF2 : |toReal sh + toReal (sl + th)| ≤ maxFinite F := by
    rw [hcv]; have := abs_add_le (toReal sh) (toReal th); linarith
  have hF : ROps.IsFinite (fastTwoSum sh (sl + th)).1 ∧ ROps.IsFinite (fastTwoSum sh (sl + th)).2 ∧
      toReal (fastTwoSum sh (sl + th)).1 + toReal (fastTwoSum sh (sl + th)).2 =
        toReal sh + toReal (sl + th) := by
    by_cases h1 : |toReal (sl + th)| ≤ |toReal sh|
    · obtain ⟨a1, a2, a3, -⟩ := fastTwoSum_spec hshf hcf h1 hF2
      exact ⟨a1, a2, a3⟩
    · rw [hcv, not_le] at h1
      obtain ⟨t, -, hK, htt⟩ := hlat (by linarith [abs_nonneg (toReal th)])
      obtain ⟨a1, a2, a3, -⟩ := fastTwoSum_spec_of_exponent_le hshf hcf (by
        rw [hcv]
        exact (Rounding.eq_zero_or_two_zpow_le_abs_of_lattice hK).imp id fun h => ⟨t, h, htt⟩) hF2
      exact ⟨a1, a2, a3⟩
  obtain ⟨hvhf, hvlf, hv⟩ := hF
  set vh := (fastTwoSum sh (sl + th)).1
  set vl := (fastTwoSum sh (sl + th)).2
  rw [hcv] at hv
  have hvl : |toReal vl| ≤ unitRoundoff F * |toReal sh + toReal th| := by
    have he := add_error_le (a := sh) (b := sl + th) hvhf
    rw [hcv] at he
    have : toReal vl = -(toReal (sh + (sl + th)) - (toReal sh + toReal th)) := by
      have : toReal vh = toReal (sh + (sl + th)) := rfl
      linarith
    rw [this, abs_neg]; exact he
  have hxy : x.toReal + y.toReal = toReal sh + toReal th + toReal tl := by
    show toReal x.hi + toReal x.lo + (toReal y.hi + toReal y.lo) = _
    rw [hshv]; linarith
  have hthsh := abs_add_le (toReal sh) (toReal th)
  by_cases hnc : |toReal th| ≤ |toReal sh + toReal th|
  · -- no cancellation: the only error is the rounding of `w`
    have htv : |toReal tl + toReal vl| ≤ maxFinite F := by
      have := abs_add_le (toReal tl) (toReal vl)
      have := mul_le_mul_of_nonneg_right hu8 (abs_nonneg (toReal sh + toReal th))
      linarith
    have hwf : ROps.IsFinite (tl + vl) := isFinite_add_of_abs_le htlf hvlf htv
    obtain ⟨-, hord, hov, herr⟩ :=
      Rounding.accurateDWPlusDW_bound_exact hu0 hu8 htl hv hvl (add_error_le hwf) hnc
    obtain ⟨hn, hval⟩ := normalize_spec (x := ⟨vh, tl + vl⟩) hvhf hwf hord
      (hov.trans (by linarith))
    refine ⟨hn, ?_⟩
    rw [hval, hxy]
    exact herr
  · -- cancellation: everything is exact
    rw [not_le] at hnc
    have hsh2 : |toReal sh| ≤ |toReal sh + toReal th| + |toReal th| := by
      calc |toReal sh| = |(toReal sh + toReal th) - toReal th| := by ring_nf
        _ ≤ _ := abs_sub _ _
    obtain ⟨t, htm, hK, htt⟩ := hlat (by linarith)
    obtain ⟨hvb, hexp⟩ := Rounding.accurateDWPlusDW_exact_of_lattice hp1 htm hK
      (isBinaryFloat_toReal th) htt hnc (by rw [← unitRoundoff_eq_zpow]; exact htl)
    have hvhv : toReal vh = toReal sh + toReal th := by
      have hn := isNearestFloat_add hvhf
      rw [hcv] at hn
      exact hn.eq_of_isBinaryFloat hvb
    have hvlv : toReal vl = 0 := by linarith
    obtain ⟨hwf, hwv⟩ := toReal_add_of_isBinaryFloat htlf hvlf
      (by rw [hvlv, add_zero]; exact isBinaryFloat_toReal tl)
      (by rw [hvlv, add_zero]; exact abs_toReal_le_maxFinite tl)
    rw [hvlv, add_zero] at hwv
    obtain ⟨hn, hval⟩ := normalize_spec_of_exponent_le (x := ⟨vh, tl + vl⟩) hvhf hwf
      (by show toReal vh = 0 ∨ ∃ E : ℤ, (2 : ℝ) ^ E ≤ |toReal vh| ∧ |toReal (tl + vl)| < 2 ^ (E + 1)
          rw [hvhv, hwv]; exact hexp)
      (by show |toReal vh + toReal (tl + vl)| ≤ maxFinite F
          rw [hvhv, hwv]
          have := abs_add_le (toReal sh + toReal th) (toReal tl)
          linarith)
    refine ⟨hn, ?_⟩
    rw [hval, hxy]
    show |toReal vh + toReal (tl + vl) - _| ≤ _
    rw [hvhv, hwv, sub_self, abs_zero]
    have h4 : 0 < 1 - 4 * unitRoundoff F := by linarith
    positivity

/-- **`add` is accurate to `5 u² / (1 - 4 u)`** (JMP 2017, Algorithm 6). For normalized
`x = ⟨a, α⟩`, `y = ⟨b, β⟩` with no overflow (`2 (|a| + |b|) ≤ maxFinite F`) and `3 ≤ p`,
`z = x.add y` is normalized and `|z - (x + y)| ≤ 5 u² / (1 - 4 u) · |x + y|`, for the unit
roundoff `u = unitRoundoff F`. No underflow hypothesis. The two cases, `a + b` a float or not, are
`add_spec_of_isBinaryFloat` and `add_spec_of_not_isBinaryFloat`. -/
theorem add_spec (hp : 3 ≤ precision F) {x y : DoubleDouble F} (hx : x.IsNormalized)
    (hy : y.IsNormalized) (hover : 2 * (|toReal x.hi| + |toReal y.hi|) ≤ maxFinite F) :
    let z := x.add y
    let u := unitRoundoff F
    z.IsNormalized ∧
      |z.toReal - (x.toReal + y.toReal)| ≤ 5 * u ^ 2 / (1 - 4 * u) * |x.toReal + y.toReal| := by
  by_cases hex : Rounding.IsBinaryFloat (precision F) (emin F) (toReal x.hi + toReal y.hi)
  · exact add_spec_of_isBinaryFloat hp hx hy hover hex
  · exact add_spec_of_not_isBinaryFloat hp hx hy hover hex

end DoubleDouble

end NumLean
