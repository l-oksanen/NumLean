module

public import NumLean.Data.Scalars.IEEE.Ops
@[expose] public section

/-!
# Decimal literals

`UnpackedFloat.ofScientific spec m e` (the slow path of `Float.ofScientific`) rounds `m · 10^e`
correctly, and small integers are converted exactly.
-/

namespace Float.Model.UnpackedFloat

variable {spec : Format}

/-- Rounding is exact when the mantissa fits. -/
theorem round_exact (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) (he : spec.minExponent ≤ e)
    (hb : m.log2 + 1 ≤ spec.mantissaBits) :
    toReal (UnpackedFloat.round spec s m e) = s.toReal * (m * 2 ^ e) := by
  unfold UnpackedFloat.round decreaseExponent
  simp only
  generalize ht : spec.targetExponent (totalExponent m e) = t
  have hte : t ≤ e := by
    rw [← ht, targetExponent_eq, totalExponent_eq]
    exact max_le (by omega) he
  generalize hk : (e - t).toNat = k
  have hk' : (k : ℤ) = e - t := by rw [← hk]; exact Int.toNat_of_nonneg (by omega)
  have hm' : 0 < m <<< k := by rw [Nat.shiftLeft_eq]; positivity
  have htot : totalExponent (m <<< k) (e - k) = totalExponent m e := by
    rw [totalExponent_eq, totalExponent_eq, Nat.shiftLeft_eq, log2_mul_pow hm.ne']
    push_cast; ring
  have hval : ((m <<< k : ℕ) : ℝ) * (2 : ℝ) ^ (e - k) = m * 2 ^ e := by
    rw [Nat.shiftLeft_eq, zpow_sub₀ (by norm_num)]; push_cast
    rw [zpow_natCast]; field_simp
  have hle : e - k ≤ spec.targetExponent (totalExponent (m <<< k) (e - k)) := by
    rw [htot, ht]; omega
  rw [toReal_roundWithAccuracy_exact spec s (m <<< k) (e - k) hm' (by rw [htot, ht]; omega), hval]

theorem isFinite_round (s : Sign) (m : ℕ) (e : ℤ) :
    (UnpackedFloat.round spec s m e).isFinite = true := by
  unfold UnpackedFloat.round; simp only; exact isFinite_roundWithAccuracy _ _ _ _ _

theorem isFinite_ofNat (n : ℕ) : (UnpackedFloat.ofNat spec n).isFinite = true := by
  unfold UnpackedFloat.ofNat UnpackedFloat.ofInt UnpackedFloat.normalize
  split
  · exact isFinite_round _ _ _
  · rfl
  · exact isFinite_round _ _ _

/-- Packing does not overflow for values below `2^K` when `K` fits the exponent range. -/
theorem unpack_pack_finite_of_lt {s : Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (hc : IsCanonical spec (.finite s m e hm)) (K : ℤ) (hv : (m : ℝ) * 2 ^ e < 2 ^ K)
    (hK : K + spec.exponentBias + spec.mantissaBitsWithoutImplicit + 1 ≤ 2 ^ spec.exponentBits) :
    UnpackedFloat.unpack spec (UnpackedFloat.pack spec (.finite s m e hm)) = .finite s m e hm := by
  apply unpack_pack_finite_of_fitsExponentRange hc
  have h1 : (2 : ℝ) ^ e < 2 ^ K := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [(by positivity : (0 : ℝ) < 2 ^ e)]
  have heK : e < K := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp h1
  have hmin := hc.1
  rw [Format.minExponent_eq] at hmin
  unfold FitsExponentRange
  have : ((2 ^ spec.exponentBits : ℕ) : ℤ) = 2 ^ spec.exponentBits := by push_cast; rfl
  omega

theorem ofNat_isCanonical (n : ℕ) : IsCanonical spec (UnpackedFloat.ofNat spec n) := by
  unfold UnpackedFloat.ofNat UnpackedFloat.ofInt
  exact normalize_isCanonical _ _ _ (le_of_lt (Format.minExponent_neg spec))

/-- Small naturals convert exactly. -/
theorem ofNat_exact (n : ℕ) (hn : n.log2 + 1 ≤ spec.mantissaBits) :
    toReal (UnpackedFloat.ofNat spec n) = n := by
  unfold UnpackedFloat.ofNat UnpackedFloat.ofInt UnpackedFloat.normalize
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [toReal]
  · rw [Int.compare_eq_gt.mpr (by exact_mod_cast h)]
    simp only [Int.toNat_natCast]
    have := round_exact (spec := spec) .positive n 0 h (le_of_lt (Format.minExponent_neg spec)) hn
    simpa [Sign.toReal] using this

/-- Multiplying two finite positive values, not necessarily canonical, when the exponent of
the product is low enough. -/
private theorem mul_finite_err (m₁ m₂ : ℕ) (e₁ e₂ : ℤ) (s₁ s₂ : Sign) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (he : e₁ + e₂ ≤ spec.targetExponent (totalExponent (m₁ * m₂) (e₁ + e₂))) :
    let r := UnpackedFloat.mul spec (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂)
    IsCanonical spec r ∧
    |toReal r - toReal (.finite s₁ m₁ e₁ hm₁) * toReal (.finite s₂ m₂ e₂ hm₂)|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) *
          |toReal (.finite s₁ m₁ e₁ hm₁) * toReal (.finite s₂ m₂ e₂ hm₂)|
        + (2 : ℝ) ^ spec.minExponent / 2 := by
  intro r
  simp only [r, UnpackedFloat.mul]
  have hs := And.intro
    (roundWithAccuracy_isCanonical spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact
      ((m₁ * m₂ : ℕ) : ℝ) (ExtendedMantissa.approximates_exact _) he)
    (abs_toReal_roundWithAccuracy_sub_le spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact
      ((m₁ * m₂ : ℕ) : ℝ) (ExtendedMantissa.approximates_exact _) he)
  have hh := half_ulp_le_of_le_targetExponent spec (m₁ * m₂) (e₁ + e₂) _ le_rfl he
  have hv : toReal (.finite s₁ m₁ e₁ hm₁) * toReal (.finite s₂ m₂ e₂ hm₂)
      = (s₁ * s₂).toReal * (((m₁ * m₂ : ℕ) : ℝ) * 2 ^ (e₁ + e₂)) := by
    simp only [toReal, Sign.toReal_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
  have habs : |toReal (.finite s₁ m₁ e₁ hm₁) * toReal (.finite s₂ m₂ e₂ hm₂)|
      = ((m₁ * m₂ : ℕ) : ℝ) * 2 ^ (e₁ + e₂) := by
    rw [hv, abs_mul, Sign.abs_toReal, one_mul, abs_of_nonneg (by positivity)]
  refine ⟨hs.1, ?_⟩
  rw [habs, hv]
  exact hs.2.trans hh

theorem mul_finite_isCanonical (m₁ m₂ : ℕ) (e₁ e₂ : ℤ) (s₁ s₂ : Sign) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂)
    (he : e₁ + e₂ ≤ spec.targetExponent (totalExponent (m₁ * m₂) (e₁ + e₂))) :
    IsCanonical spec (UnpackedFloat.mul spec (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂)) :=
  (mul_finite_err m₁ m₂ e₁ e₂ s₁ s₂ hm₁ hm₂ he).1

/-- Multiplying two finite values, not necessarily canonical, when the exponent of the product
is low enough. -/
theorem toReal_mul_finite_error_le (m₁ m₂ : ℕ) (e₁ e₂ : ℤ) (s₁ s₂ : Sign) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂)
    (he : e₁ + e₂ ≤ spec.targetExponent (totalExponent (m₁ * m₂) (e₁ + e₂))) :
    |toReal (UnpackedFloat.mul spec (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))
        - toReal (.finite s₁ m₁ e₁ hm₁) * toReal (.finite s₂ m₂ e₂ hm₂)|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) *
          |toReal (.finite s₁ m₁ e₁ hm₁) * toReal (.finite s₂ m₂ e₂ hm₂)|
        + (2 : ℝ) ^ spec.minExponent / 2 :=
  (mul_finite_err m₁ m₂ e₁ e₂ s₁ s₂ hm₁ hm₂ he).2

/-- Dividing two finite values (no canonicity needed). -/
private theorem div_finite_err (m₁ m₂ : ℕ) (e₁ e₂ : ℤ) (s₁ s₂ : Sign) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    let r := UnpackedFloat.div spec (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂)
    IsCanonical spec r ∧
    |toReal r - toReal (.finite s₁ m₁ e₁ hm₁) / toReal (.finite s₂ m₂ e₂ hm₂)|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) *
          |toReal (.finite s₁ m₁ e₁ hm₁) / toReal (.finite s₂ m₂ e₂ hm₂)|
        + (2 : ℝ) ^ spec.minExponent / 2 := by
  intro r
  simp only [r, UnpackedFloat.div]
  obtain ⟨w, hw, hwv, he⟩ := exists_approximates_divCore (spec := spec) m₁ e₁ m₂ e₂ hm₁ hm₂
  have hs := And.intro (roundWithAccuracy_isCanonical spec (s₁ / s₂) _ _ _ w hw he)
    (abs_toReal_roundWithAccuracy_sub_le spec (s₁ / s₂) _ _ _ w hw he)
  have hwm := hw.le
  rw [ofMantissaAndAccuracy_mantissa] at hwm
  have hh := half_ulp_le_of_le_targetExponent spec _ _ w hwm he
  rw [hwv] at hs hh
  have hv : toReal (.finite s₁ m₁ e₁ hm₁) / toReal (.finite s₂ m₂ e₂ hm₂)
      = (s₁ / s₂).toReal * ((m₁ * 2 ^ e₁) / (m₂ * 2 ^ e₂)) := by
    simp only [toReal, Sign.toReal_div]
    field_simp
    cases s₂ <;> cases s₁ <;> simp [Sign.toReal]
  have habs : |toReal (.finite s₁ m₁ e₁ hm₁) / toReal (.finite s₂ m₂ e₂ hm₂)|
      = (m₁ * 2 ^ e₁) / (m₂ * 2 ^ e₂) := by
    rw [hv, abs_mul, Sign.abs_toReal, one_mul, abs_of_nonneg (by positivity)]
  refine ⟨hs.1, ?_⟩
  rw [habs, hv]
  exact hs.2.trans hh

theorem div_finite_isCanonical (m₁ m₂ : ℕ) (e₁ e₂ : ℤ) (s₁ s₂ : Sign) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) :
    IsCanonical spec (UnpackedFloat.div spec (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂)) :=
  (div_finite_err m₁ m₂ e₁ e₂ s₁ s₂ hm₁ hm₂).1

/-- Dividing two finite values (no canonicity needed). -/
theorem toReal_div_finite_error_le (m₁ m₂ : ℕ) (e₁ e₂ : ℤ) (s₁ s₂ : Sign) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) :
    |toReal (UnpackedFloat.div spec (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))
        - toReal (.finite s₁ m₁ e₁ hm₁) / toReal (.finite s₂ m₂ e₂ hm₂)|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) *
          |toReal (.finite s₁ m₁ e₁ hm₁) / toReal (.finite s₂ m₂ e₂ hm₂)|
        + (2 : ℝ) ^ spec.minExponent / 2 :=
  (div_finite_err m₁ m₂ e₁ e₂ s₁ s₂ hm₁ hm₂).2

/-- `UnpackedFloat.ofScientific` rounds `m · 10^e` correctly. `hη` covers the cut-off to zero
for tiny exponents. -/
private theorem ofScientific_spec (m : ℕ) (e : ℤ) :
    IsCanonical spec (UnpackedFloat.ofScientific spec m e) ∧
    (2 * (10 : ℝ) ^ (-((2 ^ spec.exponentBits : ℕ) + 1 : ℤ)) ≤ (2 : ℝ) ^ spec.minExponent / 2 →
      (UnpackedFloat.ofScientific spec m e).isFinite = true →
      |toReal (UnpackedFloat.ofScientific spec m e) - m * (10 : ℝ) ^ e|
        ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |m * (10 : ℝ) ^ e|
          + (2 : ℝ) ^ spec.minExponent / 2) := by
  have hp := two_le_mantissaBits spec
  have hη0 : (0 : ℝ) ≤ 2 ^ spec.minExponent / 2 := by positivity
  unfold UnpackedFloat.ofScientific
  by_cases hm : m = 0
  · subst hm; simp [IsCanonical, toReal, hη0]
  simp only [hm, ↓reduceDIte]
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  by_cases hbig : e > 2 ^ spec.exponentBits
  · simp only [hbig, ↓reduceIte]; exact ⟨trivial, fun _ h => by simp [isFinite] at h⟩
  simp only [hbig, ↓reduceIte]
  by_cases htiny : e < -((2 ^ spec.exponentBits : ℤ) + m.log2)
  · simp only [htiny, ↓reduceIte]
    refine ⟨trivial, fun hη _ => ?_⟩
    simp only [toReal, zero_sub, abs_neg]
    have hv : 0 ≤ (m : ℝ) * 10 ^ e := by positivity
    rw [abs_of_nonneg hv]
    -- `m · 10^e < 2 · 10^(-(2^eb + 1))`
    have hl := log2_bounds hm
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
    have : 0 ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * (m * 10 ^ e) := by positivity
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
      rw [targetExponent_eq, totalExponent_eq]
      apply le_max_of_le_left; omega
    have := mul_finite_err (spec := spec) _ _ _ _ .positive .positive hsh h10 he
    have hv : toReal (.finite .positive (m <<< spec.mantissaBits) (-(spec.mantissaBits : ℤ)) hsh) *
        toReal (.finite .positive (10 ^ e.toNat) 0 h10) = m * (10 : ℝ) ^ e := by
      simp only [toReal, Sign.toReal, one_mul, zpow_zero, mul_one, Nat.shiftLeft_eq]
      push_cast
      rw [← zpow_natCast (10 : ℝ), Int.toNat_of_nonneg hpos, zpow_neg]
      field_simp
      exact (zpow_natCast _ _).symm
    rw [hv] at this
    exact ⟨this.1, fun _ _ => this.2⟩
  · simp only [hpos, ↓reduceIte]
    have h10 : 0 < 10 ^ (-e).toNat := by positivity
    have := div_finite_err (spec := spec) m (10 ^ (-e).toNat) 0 0 .positive .positive hm0 h10
    have hv : toReal (.finite .positive m 0 hm0) / toReal (.finite .positive (10 ^ (-e).toNat) 0 h10)
        = m * (10 : ℝ) ^ e := by
      simp only [toReal, Sign.toReal, one_mul, zpow_zero, mul_one]
      push_cast
      rw [← zpow_natCast (10 : ℝ), Int.toNat_of_nonneg (by omega)]
      rw [show e = -(-e) by ring, zpow_neg (10 : ℝ) (-e), neg_neg, div_eq_mul_inv]
    rw [hv] at this
    exact ⟨this.1, fun _ _ => this.2⟩

theorem ofScientific_isCanonical (m : ℕ) (e : ℤ) :
    IsCanonical spec (UnpackedFloat.ofScientific spec m e) :=
  (ofScientific_spec m e).1

/-- `UnpackedFloat.ofScientific` rounds `m · 10^e` correctly. `hη` covers the cut-off to zero
for tiny exponents. -/
theorem toReal_ofScientific_error_le (m : ℕ) (e : ℤ)
    (hη : 2 * (10 : ℝ) ^ (-((2 ^ spec.exponentBits : ℕ) + 1 : ℤ)) ≤ (2 : ℝ) ^ spec.minExponent / 2)
    (h : (UnpackedFloat.ofScientific spec m e).isFinite = true) :
    |toReal (UnpackedFloat.ofScientific spec m e) - m * (10 : ℝ) ^ e|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |m * (10 : ℝ) ^ e|
        + (2 : ℝ) ^ spec.minExponent / 2 :=
  (ofScientific_spec m e).2 hη h

end Float.Model.UnpackedFloat
