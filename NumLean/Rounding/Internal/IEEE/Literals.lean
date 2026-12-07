/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Grid

@[expose] public section

/-!
# Decimal literals

The format-generic part of the laws of `ofScientific` and of the constants: the exact values of the
table entries and of small naturals, and the error of both paths of core's `ofScientific`
(`ofScientific_error_le_of_table`). The per-type laws (`Float64.Lemmas.ofScientific_error_le`, ...) only
state the shape of the type's `ofScientific` and apply it; `π` is `toReal_of_unpack_eq_finite` and
`abs_toReal_sub_le_of_unpack_eq` with the per-type `unpack` equation and numeric bound.

It serves `Rounding/Instances.lean`: the per-type literal laws are applications of these.
-/

namespace NumLean

open Float.Model

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

theorem toReal_of_unpack_eq_finite {x : F} {M : ℕ} {E : ℤ} {hM : 0 < M}
    (hx : unpack x = .finite .positive M E hM) : ROps.IsFinite x ∧ toReal x = M * 2 ^ E := by
  rw [isFinite_iff, toReal_def, hx]
  exact ⟨rfl, by simp [UnpackedFloat.toReal, Sign.toReal]⟩

/-- The mantissa of `10 ^ e` normalized to `p` bits: `10 ^ e * 2 ^ (p - 1) / 2 ^ L`, where `L` is
the binary logarithm of `10 ^ e`. -/
def pow10Mantissa (p e : ℕ) : ℕ := 10 ^ e * 2 ^ (p - 1) / 2 ^ Nat.log2 (10 ^ e)

/-- The exponent of `10 ^ e` normalized to `p` bits: `L - (p - 1)` (see `pow10Mantissa`). -/
def pow10Exponent (p e : ℕ) : ℤ := (Nat.log2 (10 ^ e) : ℤ) - ((p - 1 : ℕ) : ℤ)

/-- `10 ^ e` is exact in `F` if `x` unpacks to its normalized form `pow10Mantissa * 2 ^
pow10Exponent`, and the division in `pow10Mantissa` is exact. The table entries of a type's
`ofScientific` are of this form; `rfl` proves `hx` and `decide` proves `hdiv`. -/
theorem toReal_of_unpack_eq_pow_ten {x : F} {e : ℕ}
    {hM : 0 < pow10Mantissa (precision F) e}
    (hx : unpack x = .finite .positive (pow10Mantissa (precision F) e)
      (pow10Exponent (precision F) e) hM)
    (hdiv : 2 ^ Nat.log2 (10 ^ e) ∣ 10 ^ e * 2 ^ (precision F - 1)) :
    ROps.IsFinite x ∧ toReal x = 10 ^ e := by
  refine (toReal_of_unpack_eq_finite hx).imp_right fun hv => hv.trans ?_
  have h1 : (pow10Mantissa (precision F) e : ℝ) * 2 ^ Nat.log2 (10 ^ e) =
      10 ^ e * 2 ^ ((format F).mantissaBits - 1) := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  rw [pow10Exponent, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, ← mul_div_assoc, h1]
  field_simp

/-- The natural numbers below `2 ^ p` are exact in `F`. -/
theorem toReal_of_unpack_eq_ofNat {x : F} {n : ℕ}
    (hx : unpack x = UnpackedFloat.unpack (format F)
      (UnpackedFloat.pack (format F) (UnpackedFloat.ofNat (format F) n)))
    (hn : n < 2 ^ (format F).mantissaBits) : ROps.IsFinite x ∧ toReal x = n := by
  have hx' := hx.trans (unpack_pack_ofNat n hn (fitsExponentRange_zero (F := F)))
  have hlog : n.log2 + 1 ≤ (format F).mantissaBits := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have := Format.two_le_mantissaBits (format F)
      subst h; simp; omega
    · exact (Nat.log2_lt h.ne').mpr hn
  rw [isFinite_iff, toReal_def, hx']
  exact ⟨isFinite_ofNat n, toReal_ofNat n hlog⟩

/-- The fast path of core's `ofScientific`: both `x = m` and `y = 10 ^ e` are exact, and the result
is one rounded multiplication or division. -/
theorem ofScientific_fast_error_le {x y : F} {m e : ℕ} {s : Bool}
    (hxf : ROps.IsFinite x) (hx : toReal x = m) (hyf : ROps.IsFinite y) (hy : toReal y = 10 ^ e)
    (h : ROps.IsFinite (if s then x / y else x * y)) :
    |toReal (if s then x / y else x * y) - scientificValue m s e| ≤
      unitRoundoff F * |scientificValue m s e| + underflowBound F := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    have := mul_error_le h
    rwa [hx, hy, show (m : ℝ) * 10 ^ e = scientificValue m false e by
      simp [scientificValue]] at this
  · simp only [↓reduceIte] at h ⊢
    have := div_error_le hxf hyf h
    rwa [hx, hy, show (m : ℝ) / 10 ^ e = scientificValue m true e by
      simp [scientificValue, zpow_neg, div_eq_mul_inv]] at this

/-- The slow path of core's `ofScientific`: the correctly rounded `m · 10 ^ (±e)`. -/
theorem ofScientific_slow_error_le {x : F} {m e : ℕ} {s : Bool}
    (hx : unpack x = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F)
      (UnpackedFloat.ofScientific (format F) m (if s then Int.negOfNat e else Int.ofNat e))))
    (h : ROps.IsFinite x) :
    |toReal x - scientificValue m s e| ≤
      unitRoundoff F * |scientificValue m s e| + underflowBound F := by
  have hp : (format F).mantissaBits ≤ 2 ^ (format F).exponentBits := by
    have h1 := (fitsExponentRange_zero_iff _).1 (fitsExponentRange_zero (F := F))
    have h2 : 2 ^ ((format F).exponentBits - 1) ≤ 2 ^ (format F).exponentBits :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have h3 := Nat.two_pow_pos ((format F).exponentBits - 1)
    unfold Format.exponentBias at h1
    omega
  have hc := ofScientific_isCanonical (spec := format F) m
    (if s then Int.negOfNat e else Int.ofNat e)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc hx h
  have := toReal_ofScientific_error_le (spec := format F) m
    (if s then Int.negOfNat e else Int.ofNat e) hp hf
  have hsv : (m : ℝ) * 10 ^ (if s then Int.negOfNat e else Int.ofNat e) =
      scientificValue m s e := by
    cases s <;> simp [scientificValue, Int.negOfNat_eq]
  rw [hsv] at this
  rw [unitRoundoff_eq, underflowBound_eq, he]
  exact this

/-- The error law of a decimal literal, from the shape of the type's `ofScientific` `f` (core's
`Float.ofScientific`, `Float32.ofScientific`).

* `hfast`: for `m < 2 ^ P` and `e ≤ E`, `f m s e` is the quotient or product of `ofN m` (a
  conversion of `m : UInt64`) and the table entry `pow e`;
* `hslow`: otherwise `f m s e` unpacks like the model's `ofScientific`;
* `hofN`: `ofN` is the model's exact conversion of a natural number;
* `hpow`: the table entries `pow e`, `e ≤ E`, are exactly `10 ^ e`;
* `P` is at most the number of mantissa bits (so `m` is exact) and at most `64`. -/
theorem ofScientific_error_le_of_table {P E : ℕ} {f : ℕ → Bool → ℕ → F} {ofN : UInt64 → F}
    {pow : ℕ → F} (hP : P ≤ precision F) (hP64 : P ≤ 64)
    (hofN : ∀ n : UInt64, unpack (ofN n) = UnpackedFloat.unpack (format F)
      (UnpackedFloat.pack (format F) (UnpackedFloat.ofNat (format F) n.toNat)))
    (hpow : ∀ e ≤ E, ROps.IsFinite (pow e) ∧ toReal (pow e) = 10 ^ e)
    (hfast : ∀ (m : ℕ) (s : Bool) (e : ℕ), m < 2 ^ P → e ≤ E →
      f m s e = if s then ofN m.toUInt64 / pow e else ofN m.toUInt64 * pow e)
    (hslow : ∀ (m : ℕ) (s : Bool) (e : ℕ), ¬ (m < 2 ^ P ∧ e ≤ E) →
      unpack (f m s e) = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F)
        (UnpackedFloat.ofScientific (format F) m
          (if s then Int.negOfNat e else Int.ofNat e))))
    {m : ℕ} {s : Bool} {e : ℕ} (h : ROps.IsFinite (f m s e)) :
    |toReal (f m s e) - scientificValue m s e| ≤
      unitRoundoff F * |scientificValue m s e| + underflowBound F := by
  by_cases hfa : m < 2 ^ P ∧ e ≤ E
  · rw [hfast m s e hfa.1 hfa.2] at h ⊢
    have hm64 : m < 2 ^ 64 := lt_of_lt_of_le hfa.1 (Nat.pow_le_pow_right (by norm_num) hP64)
    have hn' : m.toUInt64.toNat = m := by
      simp only [Nat.toUInt64]; exact Nat.mod_eq_of_lt hm64
    have hu := hofN m.toUInt64
    rw [hn'] at hu
    have hx := toReal_of_unpack_eq_ofNat (x := ofN m.toUInt64) (n := m) hu
      (lt_of_lt_of_le hfa.1 (Nat.pow_le_pow_right (by norm_num) hP))
    obtain ⟨hyf, hyv⟩ := hpow e hfa.2
    exact ofScientific_fast_error_le hx.1 hx.2 hyf hyv h
  · exact ofScientific_slow_error_le (hslow m s e hfa) h

/-- A value that unpacks to the positive finite `M * 2 ^ E` is within `b` of `r` if `M * 2 ^ E`
is. For `π` and the other constants of a type, whose `unpack` equation is `rfl`. -/
theorem abs_toReal_sub_le_of_unpack_eq {x : F} {M : ℕ} {E : ℤ} {hM : 0 < M} {r b : ℝ}
    (hx : unpack x = .finite .positive M E hM) (h : |(M : ℝ) * 2 ^ E - r| ≤ b) :
    |toReal x - r| ≤ b := by
  rwa [(toReal_of_unpack_eq_finite hx).2]

end IEEEBinary

end NumLean
