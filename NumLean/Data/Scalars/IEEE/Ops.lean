module

public import NumLean.Data.Scalars.IEEE.Pack
@[expose] public section

/-!
# The arithmetic operations of `UnpackedFloat`

For canonical inputs, `add`, `sub`, `mul`, `div` and `neg` return canonical results that satisfy
the standard model, and non-finite inputs give non-finite results (except `x / ∞ = 0`). Rounding
is exact on mantissas of at most `p` bits (`round_exact`, `toReal_normalize_of_natAbs_lt`), so
`add` and `sub` are exact when the exact result is below `2^p` units of the smaller exponent
(`toReal_sub_finite_of_abs_lt`).
-/

namespace Float.Model.UnpackedFloat

variable {spec : Format}

/-! ## Signs -/

@[simp] theorem Sign.toReal_mul (s₁ s₂ : Sign) : (s₁ * s₂).toReal = s₁.toReal * s₂.toReal := by
  cases s₁ <;> cases s₂ <;> simp [Sign.toReal]

theorem Sign.div_eq_mul (s₁ s₂ : Sign) : s₁ / s₂ = s₁ * s₂ := by
  cases s₁ <;> cases s₂ <;> rfl

@[simp] theorem Sign.toReal_div (s₁ s₂ : Sign) : (s₁ / s₂).toReal = s₁.toReal * s₂.toReal := by
  rw [Sign.div_eq_mul, Sign.toReal_mul]

@[simp] theorem Sign.toReal_neg (s : Sign) : (-s).toReal = -s.toReal := by
  cases s <;> simp [Sign.toReal]

theorem Sign.cast_apply (s : Sign) (n : ℕ) : ((s.apply n : ℤ) : ℝ) = s.toReal * n := by
  cases s <;> simp [Sign.apply, Sign.toReal]

theorem _root_.Float.Model.Format.minExponent_neg (spec : Format) : spec.minExponent < 0 := by
  have := spec.he
  have : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h' : (2 : ℤ) ≤ 2 ^ (spec.exponentBits - 1) := by exact_mod_cast this
  have := two_le_mantissaBits spec
  unfold Format.minExponent; omega

theorem log2_mul_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) : (m * 2 ^ k).log2 = m.log2 + k := by
  have hl := log2_bounds hm
  rw [Nat.log2_eq_iff (by positivity)]
  constructor
  · rw [pow_add]; exact Nat.mul_le_mul_right _ hl.1
  · rw [show m.log2 + k + 1 = (m.log2 + 1) + k by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hl.2 (by positivity)

/-! ## `round` and `normalize` -/

/-- Exact inputs at an exponent `≥ minExponent` round with relative error `2⁻ᵖ`, no underflow
term (the underflow range is a fixed-point grid that contains the input). -/
private theorem round_spec (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) (he : spec.minExponent ≤ e) :
    IsCanonical spec (UnpackedFloat.round spec s m e) ∧
    |toReal (UnpackedFloat.round spec s m e) - s.toReal * (m * 2 ^ e)|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * (m * 2 ^ e) := by
  unfold UnpackedFloat.round decreaseExponent
  simp only
  generalize ht : spec.targetExponent (totalExponent m e) = t
  generalize hk : (e - t).toNat = k
  have hk' : (k : ℤ) = max (e - t) 0 := by rw [← hk]; omega
  have hm' : 0 < m <<< k := by rw [Nat.shiftLeft_eq]; positivity
  have htot : totalExponent (m <<< k) (e - k) = totalExponent m e := by
    rw [totalExponent_eq, totalExponent_eq, Nat.shiftLeft_eq, log2_mul_pow hm.ne']
    push_cast; ring
  have hval : ((m <<< k : ℕ) : ℝ) * (2 : ℝ) ^ (e - k) = m * 2 ^ e := by
    rw [Nat.shiftLeft_eq, zpow_sub₀ (by norm_num)]; push_cast
    rw [zpow_natCast]; field_simp
  have hle : e - k ≤ spec.targetExponent (totalExponent (m <<< k) (e - k)) := by
    rw [htot, ht]; omega
  have hspec := And.intro
    (roundWithAccuracy_isCanonical spec s (m <<< k) (e - k) .exact (m <<< k)
      (ExtendedMantissa.approximates_exact _) hle)
    (abs_toReal_roundWithAccuracy_sub_le spec s (m <<< k) (e - k) .exact (m <<< k)
      (ExtendedMantissa.approximates_exact _) hle)
  rw [hval] at hspec
  refine ⟨hspec.1, ?_⟩
  by_cases hek : e - k = t
  · have := toReal_roundWithAccuracy_exact spec s (m <<< k) (e - k) hm' (by rw [htot, ht, hek])
    rw [this, hval, sub_self, abs_zero]
    positivity
  · refine hspec.2.trans ?_
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.shiftLeft_zero, Nat.cast_zero, sub_zero] at hspec ⊢
    rw [ht]
    have := half_ulp_le_of_normal spec m e m hm le_rfl (by rw [ht]; omega)
    rwa [ht] at this

theorem round_isCanonical (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) (he : spec.minExponent ≤ e) :
    IsCanonical spec (UnpackedFloat.round spec s m e) :=
  (round_spec s m e hm he).1

/-- Exact inputs at an exponent `≥ minExponent` round with relative error `2⁻ᵖ`, no underflow
term (the underflow range is a fixed-point grid that contains the input). -/
theorem abs_toReal_round_sub_le (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m)
    (he : spec.minExponent ≤ e) :
    |toReal (UnpackedFloat.round spec s m e) - s.toReal * (m * 2 ^ e)|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * (m * 2 ^ e) :=
  (round_spec s m e hm he).2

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

private theorem normalize_spec (M : ℤ) (e : ℤ) (zs : Sign) (he : spec.minExponent ≤ e) :
    IsCanonical spec (UnpackedFloat.normalize spec M e zs) ∧
    |toReal (UnpackedFloat.normalize spec M e zs) - (M : ℝ) * 2 ^ e|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |(M : ℝ) * 2 ^ e| := by
  unfold UnpackedFloat.normalize
  rcases lt_trichotomy M 0 with h | h | h
  · rw [Int.compare_eq_lt.mpr h]
    have hpos : 0 < (-M).toNat := by omega
    have := round_spec (spec := spec) .negative (-M).toNat e hpos he
    have hc : (((-M).toNat : ℕ) : ℝ) = -M := by
      have : ((-M).toNat : ℤ) = -M := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hc] at this
    refine ⟨this.1, ?_⟩
    have habs : |(M : ℝ) * 2 ^ e| = -M * 2 ^ e := by
      rw [abs_of_neg (mul_neg_of_neg_of_pos (by exact_mod_cast h) (by positivity : (0 : ℝ) < 2 ^ e))]; ring
    rw [habs]
    convert this.2 using 2
    simp [Sign.toReal]
  · subst h; rw [Int.compare_eq_eq.mpr rfl]
    exact ⟨trivial, by simp [toReal]⟩
  · rw [Int.compare_eq_gt.mpr h]
    have hpos : 0 < M.toNat := by omega
    have := round_spec (spec := spec) .positive M.toNat e hpos he
    have hc : ((M.toNat : ℕ) : ℝ) = M := by
      have : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hc] at this
    refine ⟨this.1, ?_⟩
    rw [abs_of_pos (mul_pos (by exact_mod_cast h) (by positivity : (0 : ℝ) < 2 ^ e))]
    convert this.2 using 2
    simp [Sign.toReal]

theorem normalize_isCanonical (M : ℤ) (e : ℤ) (zs : Sign) (he : spec.minExponent ≤ e) :
    IsCanonical spec (UnpackedFloat.normalize spec M e zs) :=
  (normalize_spec M e zs he).1

theorem abs_toReal_normalize_sub_le (M : ℤ) (e : ℤ) (zs : Sign) (he : spec.minExponent ≤ e) :
    |toReal (UnpackedFloat.normalize spec M e zs) - (M : ℝ) * 2 ^ e|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |(M : ℝ) * 2 ^ e| :=
  (normalize_spec M e zs he).2

/-- `normalize` is exact on an integer below `2^p` in absolute value, at an exponent
`≥ minExponent`. -/
theorem toReal_normalize_of_natAbs_lt (M : ℤ) (e : ℤ) (zs : Sign) (he : spec.minExponent ≤ e)
    (hM : M.natAbs < 2 ^ spec.mantissaBits) :
    toReal (UnpackedFloat.normalize spec M e zs) = M * 2 ^ e := by
  have hb : ∀ n : ℕ, 0 < n → n < 2 ^ spec.mantissaBits → n.log2 + 1 ≤ spec.mantissaBits :=
    fun n hn h => by have := (Nat.log2_lt hn.ne').mpr h; omega
  unfold UnpackedFloat.normalize
  rcases lt_trichotomy M 0 with h | h | h
  · rw [Int.compare_eq_lt.mpr h]
    have hpos : 0 < (-M).toNat := by omega
    have hc : (((-M).toNat : ℕ) : ℝ) = -M := by
      have : ((-M).toNat : ℤ) = -M := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [round_exact .negative _ e hpos he (hb _ hpos (by omega)), hc]
    simp [Sign.toReal]
  · subst h; rw [Int.compare_eq_eq.mpr rfl]; simp [toReal]
  · rw [Int.compare_eq_gt.mpr h]
    have hpos : 0 < M.toNat := by omega
    have hc : ((M.toNat : ℕ) : ℝ) = M := by
      have : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [round_exact .positive _ e hpos he (hb _ hpos (by omega)), hc]
    simp [Sign.toReal]

/-- `|M · 2^e| < 2^(p + e)` bounds the integer `M` below `2^p`. -/
private theorem natAbs_lt_of_abs_mul_lt (M e : ℤ)
    (h : |(M : ℝ) * 2 ^ e| < (2 : ℝ) ^ ((spec.mantissaBits : ℤ) + e)) :
    M.natAbs < 2 ^ spec.mantissaBits := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e),
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast] at h
  have h' : ((M.natAbs : ℕ) : ℝ) < ((2 ^ spec.mantissaBits : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast
    exact lt_of_mul_lt_mul_right h (by positivity)
  exact_mod_cast h'

/-! ## Arithmetic -/
private theorem shift_val (m : ℕ) (e t : ℤ) (h : t ≤ e) :
    ((m <<< (e - t).toNat : ℕ) : ℝ) * (2 : ℝ) ^ t = m * 2 ^ e := by
  rw [Nat.shiftLeft_eq]; push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

private theorem add_spec (x y : UnpackedFloat) (hx : IsCanonical spec x) (hy : IsCanonical spec y) :
    IsCanonical spec (UnpackedFloat.add spec x y) ∧
    ((UnpackedFloat.add spec x y).isFinite = true → x.isFinite = true ∧ y.isFinite = true ∧
      |toReal (UnpackedFloat.add spec x y) - (toReal x + toReal y)|
        ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |toReal x + toReal y|) := by
  cases x <;> cases y <;> simp only [UnpackedFloat.add]
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    have hmin : spec.minExponent ≤ min e₁ e₂ := le_min hx.1 hy.1
    have hM : (((s₁.apply ↑(decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
        s₂.apply ↑(decreaseExponent m₂ e₂ (min e₁ e₂)).1 : ℤ) : ℝ)) * 2 ^ (min e₁ e₂)
        = toReal (.finite s₁ m₁ e₁ hm₁) + toReal (.finite s₂ m₂ e₂ hm₂) := by
      simp only [decreaseExponent, Int.cast_add, Sign.cast_apply, toReal]
      rw [add_mul, mul_assoc, mul_assoc, shift_val _ _ _ (min_le_left _ _),
        shift_val _ _ _ (min_le_right _ _), mul_assoc, mul_assoc]
    have := normalize_spec (spec := spec) (s₁.apply ↑(decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
        s₂.apply ↑(decreaseExponent m₂ e₂ (min e₁ e₂)).1) (min e₁ e₂) .positive hmin
    rw [hM] at this
    exact ⟨this.1, fun _ => ⟨rfl, rfl, this.2⟩⟩
  all_goals (try split) <;> simp [isFinite, IsCanonical, toReal]
  all_goals first | exact ⟨hx, by positivity⟩ | exact ⟨hy, by positivity⟩

theorem add_isCanonical (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) : IsCanonical spec (UnpackedFloat.add spec x y) :=
  (add_spec x y hx hy).1

/-- A finite result has finite operands. -/
theorem isFinite_of_isFinite_add (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) (h : (UnpackedFloat.add spec x y).isFinite = true) :
    x.isFinite = true ∧ y.isFinite = true :=
  let h := (add_spec x y hx hy).2 h
  ⟨h.1, h.2.1⟩

theorem toReal_add_error_le (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) (h : (UnpackedFloat.add spec x y).isFinite = true) :
    |toReal (UnpackedFloat.add spec x y) - (toReal x + toReal y)|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |toReal x + toReal y| :=
  ((add_spec x y hx hy).2 h).2.2

/-- `add` of two finite floats is exact when the exact sum is below `2^p` units of the
smaller exponent (the aligned integer sum then fits the mantissa). -/
theorem toReal_add_finite_of_abs_lt {s₁ : Sign} {m₁ : ℕ} {e₁ : ℤ} {hm₁ : 0 < m₁} {s₂ : Sign}
    {m₂ : ℕ} {e₂ : ℤ} {hm₂ : 0 < m₂} (hx : IsCanonical spec (.finite s₁ m₁ e₁ hm₁))
    (hy : IsCanonical spec (.finite s₂ m₂ e₂ hm₂))
    (h : |toReal (.finite s₁ m₁ e₁ hm₁) + toReal (.finite s₂ m₂ e₂ hm₂)|
      < (2 : ℝ) ^ ((spec.mantissaBits : ℤ) + min e₁ e₂)) :
    toReal (UnpackedFloat.add spec (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))
      = toReal (.finite s₁ m₁ e₁ hm₁) + toReal (.finite s₂ m₂ e₂ hm₂) := by
  simp only [UnpackedFloat.add]
  have hM : (((s₁.apply ↑(decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
      s₂.apply ↑(decreaseExponent m₂ e₂ (min e₁ e₂)).1 : ℤ) : ℝ)) * 2 ^ (min e₁ e₂)
      = toReal (.finite s₁ m₁ e₁ hm₁) + toReal (.finite s₂ m₂ e₂ hm₂) := by
    simp only [decreaseExponent, Int.cast_add, Sign.cast_apply, toReal]
    rw [add_mul, mul_assoc, mul_assoc, shift_val _ _ _ (min_le_left _ _),
      shift_val _ _ _ (min_le_right _ _), mul_assoc, mul_assoc]
  rw [← hM] at h ⊢
  exact toReal_normalize_of_natAbs_lt _ _ _ (le_min hx.1 hy.1) (natAbs_lt_of_abs_mul_lt _ _ h)


private theorem sub_spec (x y : UnpackedFloat) (hx : IsCanonical spec x) (hy : IsCanonical spec y) :
    IsCanonical spec (UnpackedFloat.sub spec x y) ∧
    ((UnpackedFloat.sub spec x y).isFinite = true → x.isFinite = true ∧ y.isFinite = true ∧
      |toReal (UnpackedFloat.sub spec x y) - (toReal x - toReal y)|
        ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |toReal x - toReal y|) := by
  cases x <;> cases y <;> simp only [UnpackedFloat.sub]
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    have hmin : spec.minExponent ≤ min e₁ e₂ := le_min hx.1 hy.1
    have hM : (((s₁.apply ↑(decreaseExponent m₁ e₁ (min e₁ e₂)).1 -
        s₂.apply ↑(decreaseExponent m₂ e₂ (min e₁ e₂)).1 : ℤ) : ℝ)) * 2 ^ (min e₁ e₂)
        = toReal (.finite s₁ m₁ e₁ hm₁) - toReal (.finite s₂ m₂ e₂ hm₂) := by
      simp only [decreaseExponent, Int.cast_sub, Sign.cast_apply, toReal]
      rw [sub_mul, mul_assoc, mul_assoc, shift_val _ _ _ (min_le_left _ _),
        shift_val _ _ _ (min_le_right _ _), mul_assoc, mul_assoc]
    have := normalize_spec (spec := spec) (s₁.apply ↑(decreaseExponent m₁ e₁ (min e₁ e₂)).1 -
        s₂.apply ↑(decreaseExponent m₂ e₂ (min e₁ e₂)).1) (min e₁ e₂) .positive hmin
    rw [hM] at this
    exact ⟨this.1, fun _ => ⟨rfl, rfl, this.2⟩⟩
  all_goals (try split) <;> simp [isFinite, IsCanonical, toReal]
  all_goals first | exact ⟨hx, by positivity⟩ | exact ⟨hy, by positivity⟩

theorem sub_isCanonical (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) : IsCanonical spec (UnpackedFloat.sub spec x y) :=
  (sub_spec x y hx hy).1

/-- A finite result has finite operands. -/
theorem isFinite_of_isFinite_sub (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) (h : (UnpackedFloat.sub spec x y).isFinite = true) :
    x.isFinite = true ∧ y.isFinite = true :=
  let h := (sub_spec x y hx hy).2 h
  ⟨h.1, h.2.1⟩

theorem toReal_sub_error_le (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) (h : (UnpackedFloat.sub spec x y).isFinite = true) :
    |toReal (UnpackedFloat.sub spec x y) - (toReal x - toReal y)|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |toReal x - toReal y| :=
  ((sub_spec x y hx hy).2 h).2.2

/-- `sub` of two finite floats is exact when the exact difference is below `2^p` units of the
smaller exponent (the aligned integer difference then fits the mantissa). -/
theorem toReal_sub_finite_of_abs_lt {s₁ : Sign} {m₁ : ℕ} {e₁ : ℤ} {hm₁ : 0 < m₁} {s₂ : Sign}
    {m₂ : ℕ} {e₂ : ℤ} {hm₂ : 0 < m₂} (hx : IsCanonical spec (.finite s₁ m₁ e₁ hm₁))
    (hy : IsCanonical spec (.finite s₂ m₂ e₂ hm₂))
    (h : |toReal (.finite s₁ m₁ e₁ hm₁) - toReal (.finite s₂ m₂ e₂ hm₂)|
      < (2 : ℝ) ^ ((spec.mantissaBits : ℤ) + min e₁ e₂)) :
    toReal (UnpackedFloat.sub spec (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))
      = toReal (.finite s₁ m₁ e₁ hm₁) - toReal (.finite s₂ m₂ e₂ hm₂) := by
  simp only [UnpackedFloat.sub]
  have hM : (((s₁.apply ↑(decreaseExponent m₁ e₁ (min e₁ e₂)).1 -
      s₂.apply ↑(decreaseExponent m₂ e₂ (min e₁ e₂)).1 : ℤ) : ℝ)) * 2 ^ (min e₁ e₂)
      = toReal (.finite s₁ m₁ e₁ hm₁) - toReal (.finite s₂ m₂ e₂ hm₂) := by
    simp only [decreaseExponent, Int.cast_sub, Sign.cast_apply, toReal]
    rw [sub_mul, mul_assoc, mul_assoc, shift_val _ _ _ (min_le_left _ _),
      shift_val _ _ _ (min_le_right _ _), mul_assoc, mul_assoc]
  rw [← hM] at h ⊢
  exact toReal_normalize_of_natAbs_lt _ _ _ (le_min hx.1 hy.1) (natAbs_lt_of_abs_mul_lt _ _ h)

private theorem mul_spec (x y : UnpackedFloat) (hx : IsCanonical spec x) (hy : IsCanonical spec y) :
    IsCanonical spec (UnpackedFloat.mul spec x y) ∧
    ((UnpackedFloat.mul spec x y).isFinite = true → x.isFinite = true ∧ y.isFinite = true ∧
      |toReal (UnpackedFloat.mul spec x y) - toReal x * toReal y|
        ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |toReal x * toReal y|
          + (2 : ℝ) ^ spec.minExponent / 2) := by
  cases x <;> cases y <;> simp only [UnpackedFloat.mul]
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    have he : e₁ + e₂ ≤ spec.targetExponent (totalExponent (m₁ * m₂) (e₁ + e₂)) := by
      obtain ⟨h1, -, h1''⟩ := hx
      obtain ⟨h2, -, h2''⟩ := hy
      have hp := two_le_mantissaBits spec
      have hneg := Format.minExponent_neg spec
      rw [targetExponent_eq, totalExponent_eq]
      rcases h1'' with h | h
      · have : spec.mantissaBits - 1 ≤ (m₁ * m₂).log2 :=
          (Nat.le_log2 (by positivity)).mpr (le_trans h (Nat.le_mul_of_pos_right _ hm₂))
        apply le_max_of_le_left; omega
      · rcases h2'' with h' | h'
        · have : spec.mantissaBits - 1 ≤ (m₁ * m₂).log2 :=
            (Nat.le_log2 (by positivity)).mpr (le_trans h' (Nat.le_mul_of_pos_left _ hm₁))
          apply le_max_of_le_left; omega
        · apply le_max_of_le_right; omega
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
    refine ⟨hs.1, fun _ => ⟨rfl, rfl, ?_⟩⟩
    rw [habs, hv]
    exact hs.2.trans hh
  all_goals simp [isFinite, IsCanonical, toReal]
  all_goals positivity

theorem mul_isCanonical (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) : IsCanonical spec (UnpackedFloat.mul spec x y) :=
  (mul_spec x y hx hy).1

/-- A finite result has finite operands. -/
theorem isFinite_of_isFinite_mul (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) (h : (UnpackedFloat.mul spec x y).isFinite = true) :
    x.isFinite = true ∧ y.isFinite = true :=
  let h := (mul_spec x y hx hy).2 h
  ⟨h.1, h.2.1⟩

theorem toReal_mul_error_le (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) (h : (UnpackedFloat.mul spec x y).isFinite = true) :
    |toReal (UnpackedFloat.mul spec x y) - toReal x * toReal y|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |toReal x * toReal y|
        + (2 : ℝ) ^ spec.minExponent / 2 :=
  ((mul_spec x y hx hy).2 h).2.2



theorem exists_approximates_divCore (m₁ : ℕ) (e₁ : ℤ) (m₂ : ℕ) (e₂ : ℤ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ w : ℝ, ExtendedMantissa.Approximates (ExtendedMantissa.ofMantissaAndAccuracy (divCore spec m₁ e₁ m₂ e₂).1
        (divCore spec m₁ e₁ m₂ e₂).2.2) w ∧
      w * 2 ^ (divCore spec m₁ e₁ m₂ e₂).2.1 = (m₁ * 2 ^ e₁) / (m₂ * 2 ^ e₂) ∧
      (divCore spec m₁ e₁ m₂ e₂).2.1 ≤ spec.targetExponent
        (totalExponent (divCore spec m₁ e₁ m₂ e₂).1 (divCore spec m₁ e₁ m₂ e₂).2.1) := by
  unfold divCore
  simp only
  generalize htg : min (e₁ - e₂) (spec.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂))
    = tgt
  have htg1 : tgt ≤ e₁ - e₂ := htg ▸ min_le_left _ _
  have htg2 : tgt ≤ spec.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂) :=
    htg ▸ min_le_right _ _
  generalize hk : (e₁ - e₂ - tgt).toNat = k
  have hk' : (k : ℤ) = e₁ - e₂ - tgt := by rw [← hk]; exact Int.toNat_of_nonneg (by omega)
  have hd : (0 : ℝ) < m₂ := by exact_mod_cast hm₂
  refine ⟨(m₁ <<< k / m₂ : ℕ) + ((m₁ <<< k % m₂ : ℕ) : ℝ) / m₂,
    ExtendedMantissa.approximates_ofFraction _ _ _ (Nat.mod_lt _ hm₂), ?_, ?_⟩
  · have : ((m₁ <<< k / m₂ : ℕ) : ℝ) + ((m₁ <<< k % m₂ : ℕ) : ℝ) / m₂ = (m₁ * 2 ^ k : ℕ) / m₂ := by
      rw [← Nat.shiftLeft_eq]
      field_simp
      exact_mod_cast (Nat.div_add_mod' (m₁ <<< k) m₂)
    rw [this]
    push_cast
    rw [← zpow_natCast, hk']
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    field_simp
    simp only [← zpow_add₀ h2]
    congr 1; ring
  · -- enough quotient bits
    have hp := two_le_mantissaBits spec
    by_cases hlow : tgt ≤ spec.minExponent
    · exact le_trans hlow (le_max_right _ _)
    replace hlow := not_le.mp hlow
    have hD : tgt ≤ totalExponent m₁ e₁ - totalExponent m₂ e₂ - spec.mantissaBits := by
      rw [targetExponent_eq] at htg2
      rcases max_choice (totalExponent m₁ e₁ - totalExponent m₂ e₂ - spec.mantissaBits)
        spec.minExponent with h | h
      · rwa [h] at htg2
      · rw [h] at htg2; omega
    rw [totalExponent_eq, totalExponent_eq] at hD
    have hl1 := log2_bounds hm₁.ne'
    have hl2 := log2_bounds hm₂.ne'
    -- m₁ 2^k ≥ 2^(p-1) m₂
    have hkb : m₂.log2 + spec.mantissaBits ≤ m₁.log2 + 1 + k := by omega
    have hq : 2 ^ (spec.mantissaBits - 1) ≤ m₁ <<< k / m₂ := by
      rw [Nat.le_div_iff_mul_le hm₂, Nat.shiftLeft_eq]
      calc 2 ^ (spec.mantissaBits - 1) * m₂ ≤ 2 ^ (spec.mantissaBits - 1) * 2 ^ (m₂.log2 + 1) :=
            Nat.mul_le_mul_left _ hl2.2.le
        _ = 2 ^ (spec.mantissaBits + m₂.log2) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (m₁.log2 + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ m₁.log2 * 2 ^ k := pow_add _ _ _
        _ ≤ m₁ * 2 ^ k := Nat.mul_le_mul_right _ hl1.1
    have hqpos : 0 < m₁ <<< k / m₂ := lt_of_lt_of_le (by positivity) hq
    have : spec.mantissaBits - 1 ≤ (m₁ <<< k / m₂).log2 := (Nat.le_log2 hqpos.ne').mpr hq
    rw [targetExponent_eq, totalExponent_eq]
    apply le_max_of_le_left
    omega

private theorem div_spec (x y : UnpackedFloat) (hx : IsCanonical spec x) (hy : IsCanonical spec y) :
    IsCanonical spec (UnpackedFloat.div spec x y) ∧
    (x.isFinite = true → y.isFinite = true → (UnpackedFloat.div spec x y).isFinite = true →
      |toReal (UnpackedFloat.div spec x y) - toReal x / toReal y|
        ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |toReal x / toReal y|
          + (2 : ℝ) ^ spec.minExponent / 2) := by
  cases x <;> cases y <;> simp only [UnpackedFloat.div]
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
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
      have : s₂.toReal * s₂.toReal = 1 := by cases s₂ <;> simp [Sign.toReal]
      field_simp
      cases s₂ <;> cases s₁ <;> simp [Sign.toReal]
    have habs : |toReal (.finite s₁ m₁ e₁ hm₁) / toReal (.finite s₂ m₂ e₂ hm₂)|
        = (m₁ * 2 ^ e₁) / (m₂ * 2 ^ e₂) := by
      rw [hv, abs_mul, Sign.abs_toReal, one_mul, abs_of_nonneg (by positivity)]
    refine ⟨hs.1, fun _ _ _ => ?_⟩
    rw [habs, hv]
    exact hs.2.trans hh
  all_goals simp [isFinite, IsCanonical, toReal]
  all_goals positivity

theorem div_isCanonical (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) : IsCanonical spec (UnpackedFloat.div spec x y) :=
  (div_spec x y hx hy).1

theorem toReal_div_error_le (x y : UnpackedFloat) (hx : IsCanonical spec x)
    (hy : IsCanonical spec y) (hxf : x.isFinite = true) (hyf : y.isFinite = true)
    (h : (UnpackedFloat.div spec x y).isFinite = true) :
    |toReal (UnpackedFloat.div spec x y) - toReal x / toReal y|
      ≤ (2 : ℝ) ^ (-(spec.mantissaBits : ℤ)) * |toReal x / toReal y|
        + (2 : ℝ) ^ spec.minExponent / 2 :=
  (div_spec x y hx hy).2 hxf hyf h

theorem neg_isCanonical (x : UnpackedFloat) (hx : IsCanonical spec x) :
    IsCanonical spec x.neg := by
  cases x <;> simp_all [UnpackedFloat.neg, IsCanonical]

theorem isFinite_neg (x : UnpackedFloat) : x.neg.isFinite = true ↔ x.isFinite = true := by
  cases x <;> simp [UnpackedFloat.neg, isFinite]

theorem toReal_neg (x : UnpackedFloat) : toReal x.neg = -toReal x := by
  cases x <;> simp [UnpackedFloat.neg, toReal]

/-! ## Packing results -/

theorem unpack_pack_of_isFinite {r : UnpackedFloat} (hr : IsCanonical spec r)
    (h : (UnpackedFloat.unpack spec (UnpackedFloat.pack spec r)).isFinite = true) :
    UnpackedFloat.unpack spec (UnpackedFloat.pack spec r) = r := by
  cases r with
  | notANumber => rw [unpack_pack_nan] at h; simp [isFinite] at h
  | infinity s => rw [unpack_pack_infinity] at h; simp [isFinite] at h
  | zero s => exact unpack_pack_zero s
  | finite s m e hm =>
    rcases unpack_pack_finite hr with h' | h'
    · exact h'
    · rw [h'] at h; simp [isFinite] at h

end Float.Model.UnpackedFloat
