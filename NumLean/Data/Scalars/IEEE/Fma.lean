module

public import NumLean.Data.Scalars.IEEE.Ops
@[expose] public section

/-!
# Fused multiply-add in `Float.Model`

Core's model has no fused multiply-add, so this file defines it: `UnpackedFloat.fma spec x y z` is
the exact `x * y + z` of the unpacked arguments, rounded **once** to nearest even.

* `mulExact` is `mul` without the rounding: the product of two finite floats keeps the full
  mantissa `m₁ * m₂` at the exponent `e₁ + e₂` (a non-canonical `UnpackedFloat.finite`, which the
  constructor allows); the special cases (`NaN`, `±∞`, signed zeros, `∞ * 0 = NaN`) are those of
  `mul`.
* `fma` adds `z` to it with `add`, which aligns the two mantissas as integers and rounds once
  (`normalize`); the one case where `add` returns the unrounded product, a zero `z`, rounds the
  product with `round`. Signed zeros follow `add`: the sum of two zeros of one sign keeps the sign,
  otherwise `+0`, and an exact cancellation gives `+0`.

For a canonical `z` (the factors need not be canonical: their product is exact) `fma_spec` proves:
the result is canonical; a finite result has finite arguments; the result is a nearest float of the
exact value `v = toReal x * toReal y + toReal z` (`NumLean.Rounding.IsNearestFloat`, ties in any
way), and so it is within `u |v| + η` of it (the standard model with the underflow term of `*`, as
for `mul`). For finite arguments the result is finite (`isFinite_fma_of_isFinite`, before
packing, so without overflow).
-/

namespace Float.Model.UnpackedFloat

open NumLean.Rounding

variable {spec : Format}

/-- The product of two floats without rounding: `mul` with the mantissas of two finite floats
multiplied exactly. -/
def mulExact : UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .notANumber, _ => .notANumber
  | _, .notANumber => .notANumber
  | .infinity sign₁, .infinity sign₂ => .infinity (sign₁ * sign₂)
  | .infinity sign₁, .finite sign₂ .. => .infinity (sign₁ * sign₂)
  | .finite sign₁ .., .infinity sign₂ => .infinity (sign₁ * sign₂)
  | .infinity _, .zero _ => .notANumber
  | .zero _, .infinity _ => .notANumber
  | .finite sign₁ .., .zero sign₂ => .zero (sign₁ * sign₂)
  | .zero sign₁, .finite sign₂ .. => .zero (sign₁ * sign₂)
  | .zero sign₁, .zero sign₂ => .zero (sign₁ * sign₂)
  | .finite s₁ m₁ e₁ h₁, .finite s₂ m₂ e₂ h₂ =>
    .finite (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) (Nat.mul_pos h₁ h₂)

/-- Fused multiply-add: the exact `x * y + z` rounded once, round to nearest even. -/
def fma (spec : Format) (x y z : UnpackedFloat) : UnpackedFloat :=
  match mulExact x y, z with
  | .finite s m e _, .zero _ => UnpackedFloat.round spec s m e
  | p, z => UnpackedFloat.add spec p z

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

theorem isFinite_mulExact_iff (x y : UnpackedFloat) :
    (mulExact x y).IsFinite ↔ x.IsFinite ∧ y.IsFinite := by
  cases x <;> cases y <;> simp [mulExact, IsFinite, isFinite]

theorem toReal_mulExact (x y : UnpackedFloat) :
    toReal (mulExact x y) = toReal x * toReal y := by
  cases x <;> cases y <;> simp [mulExact, toReal, Sign.toReal_mul]
  rw [zpow_add₀ (by norm_num)]
  ring

/-- A finite sum has finite operands, with no assumption on the operands. -/
theorem isFinite_of_isFinite_add_any (x y : UnpackedFloat)
    (h : (UnpackedFloat.add spec x y).IsFinite) : x.IsFinite ∧ y.IsFinite := by
  cases x <;> cases y <;> simp [UnpackedFloat.add, IsFinite, isFinite] at h ⊢
  rename_i s₁ s₂
  by_cases hs : s₁ = s₂ <;> simp [hs] at h

/-- A finite `fma` has finite operands. -/
theorem isFinite_of_isFinite_fma (x y z : UnpackedFloat) (h : (fma spec x y z).IsFinite) :
    x.IsFinite ∧ y.IsFinite ∧ z.IsFinite := by
  obtain ⟨hpf, hzf⟩ : (mulExact x y).IsFinite ∧ z.IsFinite := by
    revert h
    unfold fma
    generalize mulExact x y = p
    intro h
    cases p <;> cases z <;>
      first
      | exact isFinite_of_isFinite_add_any _ _ h
      | simp [IsFinite, isFinite]
  exact ⟨((isFinite_mulExact_iff x y).1 hpf).1, ((isFinite_mulExact_iff x y).1 hpf).2, hzf⟩

/-- Finite operands give a finite `fma` (before packing, so without overflow). -/
theorem isFinite_fma_of_isFinite (x y z : UnpackedFloat) (hx : x.IsFinite) (hy : y.IsFinite)
    (hz : z.IsFinite) : (fma spec x y z).IsFinite := by
  have hpf := (isFinite_mulExact_iff x y).2 ⟨hx, hy⟩
  unfold fma
  generalize mulExact x y = p at hpf
  cases p <;> cases z <;> first
    | (simp [IsFinite, isFinite] at hpf; done)
    | (simp [IsFinite, isFinite] at hz; done)
    | exact isFinite_add_of_isFinite _ _ hpf hz
    | exact (round_any _ _ _ ‹_›).2.1

/-- Aligning two finite floats at the smaller exponent: the integer sum of the shifted mantissas
times `2^min` is the exact sum. -/
theorem aligned_sum_value (s₁ : Sign) (m₁ : ℕ) (e₁ : ℤ) (s₂ : Sign) (m₂ : ℕ) (e₂ : ℤ) :
    (((s₁.apply ↑(decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
        s₂.apply ↑(decreaseExponent m₂ e₂ (min e₁ e₂)).1 : ℤ) : ℝ)) * 2 ^ (min e₁ e₂)
      = s₁.toReal * m₁ * 2 ^ e₁ + s₂.toReal * m₂ * 2 ^ e₂ := by
  simp only [decreaseExponent, Int.cast_add, Sign.cast_apply]
  rw [add_mul, mul_assoc, mul_assoc, shift_val _ _ _ (min_le_left _ _),
    shift_val _ _ _ (min_le_right _ _), mul_assoc, mul_assoc]

/-- A canonical float that is the exact value is its own nearest float. -/
private theorem abs_sub_le_and_isNearestFloat_of_toReal_eq {r : UnpackedFloat} {v : ℝ} (hr : IsCanonical spec r) (h : toReal r = v) :
    |toReal r - v| ≤ spec.unitRoundoff * |v| + spec.underflowBound ∧
    IsNearestFloat spec.mantissaBits spec.minExponent v (toReal r) := by
  subst h
  exact ⟨by rw [sub_self, abs_zero]; positivity, isNearestFloat_self (isBinaryFloat_toReal hr)⟩

/-- **`fma` of finite operands, `z` canonical** (the factors `x`, `y` need not be: their product
is exact): the result is canonical, within `u |v| + η` of the exact `v = x * y + z`, and a nearest
float of `v`. -/
theorem fma_finite_spec (x y z : UnpackedFloat) (hz : IsCanonical spec z) (fx : x.IsFinite)
    (fy : y.IsFinite) (fz : z.IsFinite) :
    IsCanonical spec (fma spec x y z) ∧
    |toReal (fma spec x y z) - (toReal x * toReal y + toReal z)|
      ≤ spec.unitRoundoff * |toReal x * toReal y + toReal z| + spec.underflowBound ∧
    IsNearestFloat spec.mantissaBits spec.minExponent (toReal x * toReal y + toReal z)
      (toReal (fma spec x y z)) := by
  have hpf := (isFinite_mulExact_iff x y).2 ⟨fx, fy⟩
  have hmv := toReal_mulExact x y
  rw [← hmv]
  unfold fma
  revert hpf
  generalize mulExact x y = p
  intro hpf
  cases p with
  | notANumber => simp [IsFinite, isFinite] at hpf
  | infinity sp => simp [IsFinite, isFinite] at hpf
  | zero sp =>
    cases z with
    | notANumber => simp [IsFinite, isFinite] at fz
    | infinity sz => simp [IsFinite, isFinite] at fz
    | zero sz =>
      have hc : IsCanonical spec (UnpackedFloat.add spec (.zero sp) (.zero sz)) := by
        simp only [UnpackedFloat.add]; split <;> trivial
      have hv : toReal (UnpackedFloat.add spec (.zero sp) (.zero sz)) =
          toReal (.zero sp) + toReal (.zero sz) := by
        simp only [UnpackedFloat.add]; split <;> simp [toReal]
      exact ⟨hc, abs_sub_le_and_isNearestFloat_of_toReal_eq hc hv⟩
    | finite sz mz ez hmz =>
      have hv : toReal (.zero sp) + toReal (.finite sz mz ez hmz) = toReal (.finite sz mz ez hmz) := by
        simp [toReal]
      show IsCanonical spec (.finite sz mz ez hmz) ∧ _
      rw [hv]
      exact ⟨hz, abs_sub_le_and_isNearestFloat_of_toReal_eq hz rfl⟩
  | finite sp mp ep hmp =>
    cases z with
    | notANumber => simp [IsFinite, isFinite] at fz
    | infinity sz => simp [IsFinite, isFinite] at fz
    | zero sz =>
      have hv : toReal (.finite sp mp ep hmp) + toReal (.zero sz) =
          sp.toReal * (mp * 2 ^ ep) := by
        simp [toReal, mul_assoc]
      have := round_any (spec := spec) sp mp ep hmp
      have habs : |sp.toReal * (mp * 2 ^ ep : ℝ)| = mp * 2 ^ ep := by
        rw [abs_mul, Sign.abs_toReal, one_mul, abs_of_nonneg (by positivity)]
      show IsCanonical spec (UnpackedFloat.round spec sp mp ep) ∧ _
      rw [hv, habs]
      exact ⟨this.1, this.2.2.1, this.2.2.2⟩
    | finite sz mz ez hmz =>
      have hv := aligned_sum_value sp mp ep sz mz ez
      have := normalize_any (spec := spec)
        (sp.apply ↑(decreaseExponent mp ep (min ep ez)).1 +
          sz.apply ↑(decreaseExponent mz ez (min ep ez)).1) (min ep ez) .positive
      show IsCanonical spec (UnpackedFloat.normalize spec _ _ .positive) ∧ _
      simp only [toReal]
      rw [← hv]
      exact ⟨this.1, this.2.2⟩

/-- **Specification of `fma`** (`z` canonical): the result is canonical, and if it is finite
then the operands are, and the result is a nearest float of the exact `x * y + z`, within
`u |x * y + z| + η` of it. -/
theorem fma_spec (x y z : UnpackedFloat) (hz : IsCanonical spec z) :
    IsCanonical spec (fma spec x y z) ∧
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
    refine ⟨?_, fun h => absurd h hnf⟩
    cases hr : fma spec x y z with
    | notANumber => trivial
    | infinity s => trivial
    | zero s => rw [hr] at hnf; exact absurd (by simp [IsFinite, isFinite]) hnf
    | finite s m e hm => rw [hr] at hnf; exact absurd (by simp [IsFinite, isFinite]) hnf

end Float.Model.UnpackedFloat
