/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Model.Ops
@[expose] public section

/-!
# Decimal literals

`UnpackedFloat.ofScientific spec m e` (the slow path of `Float.ofScientific`) rounds `m · 10^e`
correctly, and small integers are converted exactly.

It serves `Rounding/Internal/IEEE/Binary.lean`, and through it `Rounding/Instances.lean`.
-/

namespace Float.Model.UnpackedFloat

variable {spec : Format}

theorem isFinite_ofNat (n : ℕ) : (UnpackedFloat.ofNat spec n).IsFinite := by
  unfold UnpackedFloat.ofNat UnpackedFloat.ofInt UnpackedFloat.normalize
  split
  · exact isFinite_round _ _ _
  · rfl
  · exact isFinite_round _ _ _

theorem ofNat_isCanonical (n : ℕ) : IsCanonical spec (UnpackedFloat.ofNat spec n) := by
  unfold UnpackedFloat.ofNat UnpackedFloat.ofInt
  exact normalize_isCanonical _ _ _ (le_of_lt (Format.minExponent_neg spec))

/-- Small naturals convert exactly. -/
theorem toReal_ofNat (n : ℕ) (hn : n.log2 + 1 ≤ spec.mantissaBits) :
    toReal (UnpackedFloat.ofNat spec n) = n := by
  unfold UnpackedFloat.ofNat UnpackedFloat.ofInt UnpackedFloat.normalize
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [toReal]
  · rw [Int.compare_eq_gt.mpr (by exact_mod_cast h)]
    simp only [Int.toNat_natCast]
    have := toReal_round (spec := spec) .positive n 0 h (le_of_lt (Format.minExponent_neg spec)) hn
    simpa [Sign.toReal] using this

/-- `UnpackedFloat.ofScientific` rounds `m · 10^e` correctly, provided the cut-off to zero for tiny
exponents costs less than `underflowBound` (`Format.ofScientific_cutoff_le`). -/
private theorem ofScientific_spec (m : ℕ) (e : ℤ) :
    IsCanonical spec (UnpackedFloat.ofScientific spec m e) ∧
    (2 * (10 : ℝ) ^ (-((2 ^ spec.exponentBits : ℕ) + 1 : ℤ)) ≤ spec.underflowBound →
      (UnpackedFloat.ofScientific spec m e).IsFinite →
      |toReal (UnpackedFloat.ofScientific spec m e) - m * (10 : ℝ) ^ e|
        ≤ spec.unitRoundoff * |m * (10 : ℝ) ^ e|
          + spec.underflowBound) := by
  have hp := Format.two_le_mantissaBits spec
  have hb0 : (0 : ℝ) ≤ spec.underflowBound := by positivity
  unfold UnpackedFloat.ofScientific
  by_cases hm : m = 0
  · subst hm; simp [IsCanonical, toReal, hb0]
  simp only [hm, ↓reduceDIte]
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  by_cases hbig : e > 2 ^ spec.exponentBits
  · simp only [hbig, ↓reduceIte]; exact ⟨trivial, fun _ h => by simp [IsFinite, isFinite] at h⟩
  simp only [hbig, ↓reduceIte]
  by_cases htiny : e < -((2 ^ spec.exponentBits : ℤ) + m.log2)
  · simp only [htiny, ↓reduceIte]
    refine ⟨trivial, fun hcut _ => ?_⟩
    simp only [toReal, zero_sub, abs_neg]
    have hv : 0 ≤ (m : ℝ) * 10 ^ e := by positivity
    rw [abs_of_nonneg hv]
    -- `m · 10^e < 2 · 10^(-(2^eb + 1))`
    have hl := (Nat.log2_eq_iff hm).mp rfl
    have h10 : (10 : ℝ) ^ e ≤ 10 ^ (-((2 ^ spec.exponentBits : ℕ) + 1 : ℤ) - m.log2) :=
      zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have hm2 : (m : ℝ) < 2 * 10 ^ (m.log2 : ℤ) := by
      have : (m : ℝ) < 2 ^ (m.log2 + 1) := by exact_mod_cast hl.2
      rw [pow_succ, zpow_natCast] at *
      have : (2 : ℝ) ^ m.log2 ≤ 10 ^ m.log2 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith
    have : (m : ℝ) * 10 ^ e ≤ 2 * 10 ^ (-((2 ^ spec.exponentBits : ℕ) + 1 : ℤ)) := by
      calc (m : ℝ) * 10 ^ e ≤ (2 * 10 ^ (m.log2 : ℤ)) *
            10 ^ (-((2 ^ spec.exponentBits : ℕ) + 1 : ℤ) - m.log2) := by
            gcongr
      _ = 2 * 10 ^ (-((2 ^ spec.exponentBits : ℕ) + 1 : ℤ)) := by
            rw [mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
    have : 0 ≤ spec.unitRoundoff * (m * 10 ^ e) := by positivity
    linarith
  simp only [htiny, ↓reduceIte]
  by_cases hpos : 0 ≤ e
  · simp only [hpos, ↓reduceIte]
    have h10 : 0 < 10 ^ e.toNat := by positivity
    have hsh : 0 < m <<< spec.mantissaBits := by rw [Nat.shiftLeft_eq]; positivity
    have he : -(spec.mantissaBits : ℤ) + 0 ≤ spec.targetExponent
        (totalExponent (m <<< spec.mantissaBits * 10 ^ e.toNat) (-(spec.mantissaBits : ℤ) + 0)) := by
      have : spec.mantissaBits ≤ (m <<< spec.mantissaBits * 10 ^ e.toNat).log2 := by
        rw [Nat.le_log2 (by positivity), Nat.shiftLeft_eq]
        calc 2 ^ spec.mantissaBits ≤ m * 2 ^ spec.mantissaBits :=
              Nat.le_mul_of_pos_left _ hm0
          _ ≤ m * 2 ^ spec.mantissaBits * 10 ^ e.toNat := Nat.le_mul_of_pos_right _ h10
      rw [Format.targetExponent_eq, totalExponent_eq]
      apply le_max_of_le_left; omega
    have hc := mul_finite_isCanonical (spec := spec) _ _ _ _ .positive .positive hsh h10 he
    have herr := toReal_mul_finite_error_le (spec := spec) _ _ _ _ .positive .positive hsh h10 he
    have hv : toReal (.finite .positive (m <<< spec.mantissaBits) (-↑spec.mantissaBits) hsh) *
        toReal (.finite .positive (10 ^ e.toNat) 0 h10) = m * (10 : ℝ) ^ e := by
      simp only [toReal, Sign.toReal, one_mul, zpow_zero, mul_one, Nat.shiftLeft_eq]
      push_cast
      rw [← zpow_natCast (10 : ℝ), Int.toNat_of_nonneg hpos, zpow_neg]
      field_simp
      exact (zpow_natCast _ _).symm
    rw [hv] at herr
    exact ⟨hc, fun _ _ => herr⟩
  · simp only [hpos, ↓reduceIte]
    have h10 : 0 < 10 ^ (-e).toNat := by positivity
    have hc := div_finite_isCanonical (spec := spec) m (10 ^ (-e).toNat) 0 0 .positive .positive hm0 h10
    have herr := toReal_div_finite_error_le (spec := spec) m (10 ^ (-e).toNat) 0 0 .positive .positive hm0 h10
    have hv : toReal (.finite .positive m 0 hm0) / toReal (.finite .positive (10 ^ (-e).toNat) 0 h10)
        = m * (10 : ℝ) ^ e := by
      simp only [toReal, Sign.toReal, one_mul, zpow_zero, mul_one]
      push_cast
      rw [← zpow_natCast (10 : ℝ), Int.toNat_of_nonneg (by omega)]
      rw [show e = -(-e) by ring, zpow_neg (10 : ℝ) (-e), neg_neg, div_eq_mul_inv]
    rw [hv] at herr
    exact ⟨hc, fun _ _ => herr⟩

theorem ofScientific_isCanonical (m : ℕ) (e : ℤ) :
    IsCanonical spec (UnpackedFloat.ofScientific spec m e) :=
  (ofScientific_spec m e).1

/-- `UnpackedFloat.ofScientific` rounds `m · 10^e` correctly, for every format whose mantissa has at
most `2^exponentBits` bits (`binary16` to `binary128`; see `Format.ofScientific_cutoff_le`). -/
theorem toReal_ofScientific_error_le (m : ℕ) (e : ℤ)
    (hp : spec.mantissaBits ≤ 2 ^ spec.exponentBits)
    (h : (UnpackedFloat.ofScientific spec m e).IsFinite) :
    |toReal (UnpackedFloat.ofScientific spec m e) - m * (10 : ℝ) ^ e|
      ≤ spec.unitRoundoff * |m * (10 : ℝ) ^ e| + spec.underflowBound :=
  (ofScientific_spec m e).2 (Format.ofScientific_cutoff_le spec hp) h

end Float.Model.UnpackedFloat
