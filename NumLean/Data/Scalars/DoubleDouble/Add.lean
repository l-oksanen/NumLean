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

**Bound** (`add_spec_of_not_isBinaryFloat`). For normalized `x`, `y`, with `u = unitRoundoff F` and
`3 ≤ p`, when `a + b` is not a float (the sum of the high parts rounds), the result is normalized
and `|z - (x + y)| ≤ 5 u² / (1 - 4 u) · |x + y|`. The hypotheses are on the exact values (plan
rule 3):

* no overflow, `hover : 2 (|a| + |b|) ≤ maxFinite F` (the intermediate values are at most
  `2 (|a| + |b|)` in magnitude, and TwoSum needs `2 |a|, 2 |b| ≤ maxFinite F`);
* **no underflow hypothesis**: additions are exact in the subnormal range, and the analysis uses
  only the standard model of an addition (`add_error_le`, valid with subnormals), TwoSum, Fast2Sum
  and the grid fact that Sterbenz's cancellation is exact (`IsBinaryFloat.sub_of_sterbenz`).

Proof (`NumLean/Mathlib/Rounding/DoubleWord.lean`, in ℝ): since `a + b` is not a float, Sterbenz
excludes opposite signs with `|b| / 2 ≤ |a| ≤ 2 |b|`, so `|a| + |b| ≤ 3 |a + b|`; the result is
`S + ε₁ + ε₂` with `S` the exact sum and `ε₁`, `ε₂` the roundings of `c` and `w`, and
`|ε₁| + |ε₂| ≤ u² |S| (1 + (4 + 6 u + 7 u² + 3 u³) / (1 - 3 u)) ≤ 5 u² / (1 - 4 u) |S|`.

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

end DoubleDouble

end NumLean
