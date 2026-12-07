/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Model.Ops
@[expose] public section

/-!
# The specification of fused multiply-add in `Float.Model`

Core's `UnpackedFloat.fma spec x y z` is the exact `x * y + z` of the unpacked arguments, rounded
**once** to nearest even. Signed zeros follow `add`: the sum of two zeros of one sign keeps the
sign, otherwise `+0`, and an exact cancellation gives `+0`.

For a canonical `z`, `fma_spec` proves: a finite result has finite arguments, and it is a nearest
float of the exact value `v = toReal x * toReal y + toReal z` (`NumLean.Rounding.IsNearestFloat`,
ties in any way), and so it is within `u |v| + η` of it (the standard model with the underflow term
of `*`, as for `mul`). The result is canonical for canonical factors: core rounds the product of a
zero `z` with `roundWithAccuracy`, which never lowers an exponent, so `.finite s 1 0 _ * .finite s 1
0 _ + 0` keeps the short mantissa `1`. For finite arguments the result is finite
(`isFinite_fma_of_isFinite`, before packing, so without overflow).

It serves `Rounding/Internal/IEEE/Binary.lean`, and through it `Rounding/Instances.lean`.
-/

namespace Float.Model.UnpackedFloat

open NumLean.Rounding

variable {spec : Format}

/-! ## Rounding at any exponent

`round` and `normalize` are correctly rounded also below `minExponent`, where the exact value is
not on the grid of the format: the error is `u |v| + η`, with the underflow term (as for `mul`),
and the result is still a nearest float. -/

/-- `round` of an exact `m · 2^e` at any exponent: canonical, finite, within `u |v| + η` of
`v = ± m · 2^e`, and a nearest float of `v`. -/
theorem round_any (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) :
    IsCanonical spec (UnpackedFloat.round spec s m e) ∧
    (UnpackedFloat.round spec s m e).IsFinite ∧
    |toReal (UnpackedFloat.round spec s m e) - s.toReal * (m * 2 ^ e)|
      ≤ spec.unitRoundoff * (m * 2 ^ e) + spec.underflowBound ∧
    IsNearestFloat spec.mantissaBits spec.minExponent (s.toReal * (m * 2 ^ e))
      (toReal (UnpackedFloat.round spec s m e)) := by
  unfold UnpackedFloat.round decreaseExponent
  simp only
  generalize ht : spec.targetExponent (totalExponent m e) = t
  generalize hk : (e - t).toNat = k
  have hm' : 0 < m <<< k := by rw [Nat.shiftLeft_eq]; positivity
  have htot : totalExponent (m <<< k) (e - k) = totalExponent m e := by
    rw [totalExponent_eq, totalExponent_eq, Nat.shiftLeft_eq, Nat.log2_mul_pow hm.ne']
    push_cast; ring
  have hval : ((m <<< k : ℕ) : ℝ) * (2 : ℝ) ^ (e - k) = m * 2 ^ e := by
    rw [Nat.shiftLeft_eq, zpow_sub₀ (by norm_num)]; push_cast
    rw [zpow_natCast]; field_simp
  have hle : e - k ≤ spec.targetExponent (totalExponent (m <<< k) (e - k)) := by
    rw [htot, ht]; omega
  have hc := roundWithAccuracy_isCanonical spec s (m <<< k) (e - k) .exact (m <<< k)
    (ExtendedMantissa.approximates_exact _) hle
  have hb := abs_toReal_roundWithAccuracy_sub_le spec s (m <<< k) (e - k) .exact (m <<< k)
    (ExtendedMantissa.approximates_exact _) hle
  have hn := isNearestFloat_toReal_roundWithAccuracy spec s (m <<< k) (e - k) .exact (m <<< k)
    (ExtendedMantissa.approximates_exact _) hle
  have hh := half_ulp_le_of_le_targetExponent spec (m <<< k) (e - k) ((m <<< k : ℕ) : ℝ) le_rfl hle
  rw [hval] at hb hn hh
  rw [htot] at hb hh
  exact ⟨hc, isFinite_roundWithAccuracy _ _ _ _ _, hb.trans hh, hn⟩

/-- `normalize` of an exact `M · 2^e` at any exponent. -/
theorem normalize_any (M : ℤ) (e : ℤ) (zs : Sign) :
    IsCanonical spec (UnpackedFloat.normalize spec M e zs) ∧
    (UnpackedFloat.normalize spec M e zs).IsFinite ∧
    |toReal (UnpackedFloat.normalize spec M e zs) - (M : ℝ) * 2 ^ e|
      ≤ spec.unitRoundoff * |(M : ℝ) * 2 ^ e| + spec.underflowBound ∧
    IsNearestFloat spec.mantissaBits spec.minExponent ((M : ℝ) * 2 ^ e)
      (toReal (UnpackedFloat.normalize spec M e zs)) := by
  unfold UnpackedFloat.normalize
  rcases lt_trichotomy M 0 with h | h | h
  · rw [Int.compare_eq_lt.mpr h]
    have hpos : 0 < (-M).toNat := by omega
    have hc : (((-M).toNat : ℕ) : ℝ) = -M := by
      have : ((-M).toNat : ℤ) = -M := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have := round_any (spec := spec) .negative (-M).toNat e hpos
    rw [hc] at this
    have hv : Sign.negative.toReal * (-(M : ℝ) * 2 ^ e) = (M : ℝ) * 2 ^ e := by
      simp [Sign.toReal]
    have habs : |(M : ℝ) * 2 ^ e| = -M * 2 ^ e := by
      rw [abs_of_neg (mul_neg_of_neg_of_pos (by exact_mod_cast h)
        (by positivity : (0 : ℝ) < 2 ^ e))]; ring
    rw [hv] at this
    rw [habs]
    exact this
  · subst h; rw [Int.compare_eq_eq.mpr rfl]
    refine ⟨trivial, rfl, by simp [toReal, Format.underflowBound_nonneg], ?_⟩
    simpa [toReal] using isNearestFloat_self (p := spec.mantissaBits) (emin := spec.minExponent)
      isBinaryFloat_zero
  · rw [Int.compare_eq_gt.mpr h]
    have hpos : 0 < M.toNat := by omega
    have hc : ((M.toNat : ℕ) : ℝ) = M := by
      have : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have := round_any (spec := spec) .positive M.toNat e hpos
    rw [hc] at this
    have hv : Sign.positive.toReal * ((M : ℝ) * 2 ^ e) = (M : ℝ) * 2 ^ e := by
      simp [Sign.toReal]
    rw [hv] at this
    rw [abs_of_pos (mul_pos (by exact_mod_cast h) (by positivity : (0 : ℝ) < 2 ^ e))]
    exact this

/-! ## The specification -/

private theorem toReal_mul_finite (s₁ : Sign) (m₁ : ℕ) (e₁ : ℤ) (h₁ : 0 < m₁) (s₂ : Sign) (m₂ : ℕ)
    (e₂ : ℤ) (h₂ : 0 < m₂) :
    toReal (.finite s₁ m₁ e₁ h₁) * toReal (.finite s₂ m₂ e₂ h₂)
      = (s₁ * s₂).toReal * (((m₁ * m₂ : ℕ) : ℝ) * 2 ^ (e₁ + e₂)) := by
  simp only [toReal, Sign.toReal_mul]
  rw [zpow_add₀ (by norm_num)]
  push_cast
  ring

/-- A finite `fma` has finite operands. -/
theorem isFinite_of_isFinite_fma (x y z : UnpackedFloat) (h : (fma spec x y z).IsFinite) :
    x.IsFinite ∧ y.IsFinite ∧ z.IsFinite := by
  cases x <;> cases y <;> cases z <;> simp only [fma] at h <;> (try split at h) <;>
    simp_all [IsFinite, isFinite]

/-- Finite operands give a finite `fma` (before packing, so without overflow). -/
theorem isFinite_fma_of_isFinite (x y z : UnpackedFloat) (hx : x.IsFinite) (hy : y.IsFinite)
    (hz : z.IsFinite) : (fma spec x y z).IsFinite := by
  cases x with
  | notANumber => simp [IsFinite, isFinite] at hx
  | infinity _ => simp [IsFinite, isFinite] at hx
  | zero s₁ =>
    cases y with
    | notANumber => simp [IsFinite, isFinite] at hy
    | infinity _ => simp [IsFinite, isFinite] at hy
    | zero s₂ =>
      cases z with
      | notANumber => simp [IsFinite, isFinite] at hz
      | infinity _ => simp [IsFinite, isFinite] at hz
      | zero s₃ => simp only [fma]; split <;> rfl
      | finite _ _ _ _ => rfl
    | finite _ _ _ _ =>
      cases z with
      | notANumber => simp [IsFinite, isFinite] at hz
      | infinity _ => simp [IsFinite, isFinite] at hz
      | zero s₃ => simp only [fma]; split <;> rfl
      | finite _ _ _ _ => rfl
  | finite s₁ m₁ e₁ h₁ =>
    cases y with
    | notANumber => simp [IsFinite, isFinite] at hy
    | infinity _ => simp [IsFinite, isFinite] at hy
    | zero s₂ =>
      cases z with
      | notANumber => simp [IsFinite, isFinite] at hz
      | infinity _ => simp [IsFinite, isFinite] at hz
      | zero s₃ => simp only [fma]; split <;> rfl
      | finite _ _ _ _ => rfl
    | finite s₂ m₂ e₂ h₂ =>
      cases z with
      | notANumber => simp [IsFinite, isFinite] at hz
      | infinity _ => simp [IsFinite, isFinite] at hz
      | zero s₃ => exact isFinite_roundWithAccuracy _ _ _ _ _
      | finite s₃ m₃ e₃ h₃ => exact isFinite_normalize _ _ _

/-- Aligning two finite floats at the smaller exponent: the integer sum of the shifted mantissas
times `2^min` is the exact sum. -/
theorem aligned_sum_value (s₁ : Sign) (m₁ : ℕ) (e₁ : ℤ) (s₂ : Sign) (m₂ : ℕ) (e₂ : ℤ) :
    (((s₁.apply ↑(decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
        s₂.apply ↑(decreaseExponent m₂ e₂ (min e₁ e₂)).1 : ℤ) : ℝ)) * 2 ^ (min e₁ e₂)
      = s₁.toReal * m₁ * 2 ^ e₁ + s₂.toReal * m₂ * 2 ^ e₂ := by
  simp only [decreaseExponent, Int.cast_add, Sign.cast_apply]
  rw [add_mul, mul_assoc, mul_assoc, shift_val _ _ _ (min_le_left _ _),
    shift_val _ _ _ (min_le_right _ _), mul_assoc, mul_assoc]

/-- The product of two canonical floats is at or below the target exponent of its mantissa. -/
private theorem product_exponent_le {s₁ s₂ : Sign} {m₁ m₂ : ℕ} {e₁ e₂ : ℤ} {h₁ : 0 < m₁}
    {h₂ : 0 < m₂} (hx : IsCanonical spec (.finite s₁ m₁ e₁ h₁))
    (hy : IsCanonical spec (.finite s₂ m₂ e₂ h₂)) :
    e₁ + e₂ ≤ spec.targetExponent (totalExponent (m₁ * m₂) (e₁ + e₂)) := by
  have hneg := Format.minExponent_neg spec
  rw [Format.targetExponent_eq, totalExponent_eq]
  have hlog : ∀ m n : ℕ, 0 < m → 0 < n → 2 ^ (spec.mantissaBits - 1) ≤ m →
      spec.mantissaBits - 1 ≤ (m * n).log2 := by
    intro m n hm hn hle
    rw [Nat.le_log2 (Nat.mul_pos hm hn).ne']
    exact hle.trans (Nat.le_mul_of_pos_right _ hn)
  have hp : 1 ≤ spec.mantissaBits := by simp [Format.mantissaBits]
  rcases hx.2.2 with h1 | h1
  · have := hlog _ _ h₁ h₂ h1
    omega
  rcases hy.2.2 with h2 | h2
  · have := hlog _ _ h₂ h₁ h2
    rw [Nat.mul_comm] at this
    omega
  · omega

/-- `roundWithAccuracy` of an exact positive mantissa at any exponent: a nearest float of the
exact value, within `u |v| + η` of it. Above the target exponent no bit is dropped and the result
is the exact value, with the mantissa as given. -/
private theorem roundWithAccuracy_exact_any (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) :
    |toReal (roundWithAccuracy spec s m e .exact) - s.toReal * (m * 2 ^ e)|
      ≤ spec.unitRoundoff * (m * 2 ^ e) + spec.underflowBound ∧
    IsNearestFloat spec.mantissaBits spec.minExponent (s.toReal * (m * 2 ^ e))
      (toReal (roundWithAccuracy spec s m e .exact)) := by
  by_cases he : e ≤ spec.targetExponent (totalExponent m e)
  · have hs : (e - spec.targetExponent (totalExponent m e)).toNat = 0 := by omega
    have hr : UnpackedFloat.round spec s m e = roundWithAccuracy spec s m e .exact := by
      simp [UnpackedFloat.round, decreaseExponent, hs]
    have := round_any (spec := spec) s m e hm
    rw [hr] at this
    exact this.2.2
  · have he' := not_le.mp he
    have hr := roundWithAccuracy_exact_of_targetExponent_lt spec s m e hm he'
    have hval : toReal (.finite s m e hm) = s.toReal * (m * 2 ^ e) := by
      simp only [toReal]; ring
    rw [hr, hval, sub_self, abs_zero]
    refine ⟨by have := Format.underflowBound_nonneg spec; positivity, ?_⟩
    rw [Format.targetExponent_eq, totalExponent_eq] at he'
    obtain ⟨he₁, he₂⟩ := max_lt_iff.mp he'
    apply isNearestFloat_self
    refine ⟨s.apply m, e, he₂.le, ?_, ?_⟩
    · have hl := (Nat.log2_eq_iff hm.ne').mp rfl
      have hab : |s.apply m| = (m : ℤ) := by cases s <;> simp [Sign.apply]
      rw [hab]
      have hlt : m < 2 ^ spec.mantissaBits :=
        lt_of_lt_of_le hl.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast hlt
    · rw [Sign.cast_apply]; ring

/-- A canonical float that is the exact value is its own nearest float. -/
private theorem abs_sub_le_and_isNearestFloat_of_toReal_eq {r : UnpackedFloat} {v : ℝ} (hr : IsCanonical spec r) (h : toReal r = v) :
    |toReal r - v| ≤ spec.unitRoundoff * |v| + spec.underflowBound ∧
    IsNearestFloat spec.mantissaBits spec.minExponent v (toReal r) := by
  subst h
  exact ⟨by rw [sub_self, abs_zero]; positivity, isNearestFloat_self (isBinaryFloat_toReal hr)⟩

/-- **`fma` of finite operands, `z` canonical**: the result is within `u |v| + η` of the exact
`v = x * y + z` and a nearest float of `v`, and it is canonical for canonical factors. -/
theorem fma_finite_spec (x y z : UnpackedFloat) (hz : IsCanonical spec z) (fx : x.IsFinite)
    (fy : y.IsFinite) (fz : z.IsFinite) :
    (IsCanonical spec x → IsCanonical spec y → IsCanonical spec (fma spec x y z)) ∧
    |toReal (fma spec x y z) - (toReal x * toReal y + toReal z)|
      ≤ spec.unitRoundoff * |toReal x * toReal y + toReal z| + spec.underflowBound ∧
    IsNearestFloat spec.mantissaBits spec.minExponent (toReal x * toReal y + toReal z)
      (toReal (fma spec x y z)) := by
  cases x <;> cases y <;> cases z <;> try first
    | (simp [IsFinite, isFinite] at fx; done)
    | (simp [IsFinite, isFinite] at fy; done)
    | (simp [IsFinite, isFinite] at fz; done)
  case finite.finite.finite s₁ m₁ e₁ h₁ s₂ m₂ e₂ h₂ s₃ m₃ e₃ h₃ =>
    have hv := aligned_sum_value (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) s₃ m₃ e₃
    have := normalize_any (spec := spec)
      ((s₁ * s₂).apply ↑(decreaseExponent (m₁ * m₂) (e₁ + e₂) (min (e₁ + e₂) e₃)).1 +
        s₃.apply ↑(decreaseExponent m₃ e₃ (min (e₁ + e₂) e₃)).1) (min (e₁ + e₂) e₃) .positive
    have hsum : toReal (.finite s₁ m₁ e₁ h₁) * toReal (.finite s₂ m₂ e₂ h₂)
        + toReal (.finite s₃ m₃ e₃ h₃)
        = (((s₁ * s₂).apply ↑(decreaseExponent (m₁ * m₂) (e₁ + e₂) (min (e₁ + e₂) e₃)).1 +
          s₃.apply ↑(decreaseExponent m₃ e₃ (min (e₁ + e₂) e₃)).1 : ℤ) : ℝ)
            * 2 ^ (min (e₁ + e₂) e₃) := by
      rw [hv, toReal_mul_finite]
      simp only [toReal]
      ring
    rw [hsum]
    exact ⟨fun _ _ => this.1, this.2.2⟩
  case finite.finite.zero s₁ m₁ e₁ h₁ s₂ m₂ e₂ h₂ s₃ =>
    have hprod := Nat.mul_pos h₁ h₂
    have hv : toReal (.finite s₁ m₁ e₁ h₁) * toReal (.finite s₂ m₂ e₂ h₂) + toReal (.zero s₃)
        = (s₁ * s₂).toReal * (((m₁ * m₂ : ℕ) : ℝ) * 2 ^ (e₁ + e₂)) := by
      rw [toReal_mul_finite]; simp [toReal]
    have habs : |(s₁ * s₂).toReal * (((m₁ * m₂ : ℕ) : ℝ) * 2 ^ (e₁ + e₂))|
        = ((m₁ * m₂ : ℕ) : ℝ) * 2 ^ (e₁ + e₂) := by
      rw [abs_mul, Sign.abs_toReal, one_mul, abs_of_nonneg (by positivity)]
    have hany := roundWithAccuracy_exact_any (spec := spec) (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) hprod
    rw [hv, habs]
    refine ⟨fun hx hy => ?_, hany⟩
    exact roundWithAccuracy_isCanonical spec _ _ _ .exact _
      (ExtendedMantissa.approximates_exact _) (product_exponent_le hx hy)
  all_goals
    simp only [fma]
    first
    | exact ⟨fun _ _ => hz, abs_sub_le_and_isNearestFloat_of_toReal_eq hz (by simp [toReal])⟩
    | (split <;> exact ⟨fun _ _ => trivial,
        abs_sub_le_and_isNearestFloat_of_toReal_eq (r := .zero _) trivial (by simp [toReal])⟩)

/-- **Specification of `fma`** (`z` canonical): the result is canonical for canonical factors, and
if it is finite then the operands are, and the result is a nearest float of the exact `x * y + z`,
within `u |x * y + z| + η` of it. -/
theorem fma_spec (x y z : UnpackedFloat) (hz : IsCanonical spec z) :
    (IsCanonical spec x → IsCanonical spec y → IsCanonical spec (fma spec x y z)) ∧
    ((fma spec x y z).IsFinite → x.IsFinite ∧ y.IsFinite ∧ z.IsFinite ∧
      |toReal (fma spec x y z) - (toReal x * toReal y + toReal z)|
        ≤ spec.unitRoundoff * |toReal x * toReal y + toReal z| + spec.underflowBound ∧
      IsNearestFloat spec.mantissaBits spec.minExponent (toReal x * toReal y + toReal z)
        (toReal (fma spec x y z))) := by
  by_cases hf : x.IsFinite ∧ y.IsFinite ∧ z.IsFinite
  · obtain ⟨fx, fy, fz⟩ := hf
    obtain ⟨hc, hb, hn⟩ := fma_finite_spec x y z hz fx fy fz
    exact ⟨hc, fun _ => ⟨fx, fy, fz, hb, hn⟩⟩
  · have hnf : ¬ (fma spec x y z).IsFinite := fun h => hf (isFinite_of_isFinite_fma x y z h)
    refine ⟨fun _ _ => ?_, fun h => absurd h hnf⟩
    cases hr : fma spec x y z with
    | notANumber => trivial
    | infinity s => trivial
    | zero s => rw [hr] at hnf; exact absurd (by simp [IsFinite, isFinite]) hnf
    | finite s m e hm => rw [hr] at hnf; exact absurd (by simp [IsFinite, isFinite]) hnf

end Float.Model.UnpackedFloat
