/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Float.Model.Unpacked.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public meta import Mathlib.Tactic.Positivity.Core
public meta import Qq
@[expose] public section

/-!
# Basics of the `Float.Model` correctness proofs

The vocabulary shared by the files of `NumLean/Rounding/Internal/IEEE/`:

* `UnpackedFloat.IsFinite x` is the `Prop` form of the `Bool` test `x.isFinite`, in which the
  correctness statements about `Float.Model` are written (the scalar-level analogue is
  `ROps.IsFinite`);
* `Sign.toReal` (`±1`) and its arithmetic;
* facts about a `Format`: `two_le_mantissaBits`, `targetExponent_eq`, `minExponent_neg`,
  `minExponent_eq`, the largest finite value `spec.maxFinite = (2^p - 1) · 2^spec.maxExponent`, and
  the two named constants of the standard model, the unit roundoff
  `spec.unitRoundoff` (`2⁻ᵖ`) and the underflow bound `spec.underflowBound` (half the smallest
  subnormal), with
  `Format.ofScientific_cutoff_le`, the cut-off of decimal literals to zero.

It serves `Rounding/Internal/IEEE/Binary.lean`, and through it `Rounding/Instances.lean`.
-/

namespace Float.Model.UnpackedFloat

/-- `x` is finite: neither infinite nor NaN. -/
def IsFinite (x : UnpackedFloat) : Prop := x.isFinite = true

instance (x : UnpackedFloat) : Decidable x.IsFinite :=
  instDecidableEqBool x.isFinite true

@[simp] theorem isFinite_eq_true_iff {x : UnpackedFloat} : x.isFinite = true ↔ x.IsFinite :=
  Iff.rfl

/-! ## Signs -/

/-- `±1`. -/
def Sign.toReal : Sign → ℝ
  | .negative => -1
  | .positive => 1

@[simp] theorem Sign.abs_toReal (s : Sign) : |s.toReal| = 1 := by cases s <;> simp [Sign.toReal]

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

end Float.Model.UnpackedFloat

namespace Float.Model.Format

/-! ## Facts about a format -/

theorem two_le_mantissaBits (spec : Format) : 2 ≤ spec.mantissaBits := by
  have := spec.hm; unfold Format.mantissaBits; omega

theorem targetExponent_eq (spec : Format) (T : ℤ) :
    spec.targetExponent T = max (T - spec.mantissaBits) spec.minExponent := rfl

theorem minExponent_neg (spec : Format) : spec.minExponent < 0 := by
  have := spec.he
  have : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h' : (2 : ℤ) ≤ 2 ^ (spec.exponentBits - 1) := by exact_mod_cast this
  have := two_le_mantissaBits spec
  unfold Format.minExponent; omega

theorem minExponent_eq (spec : Format) :
    spec.minExponent = 1 - ((spec.exponentBias : ℕ) : ℤ) - spec.mantissaBitsWithoutImplicit := by
  have := spec.he
  have h1 : 1 ≤ 2 ^ (spec.exponentBits - 1) := Nat.one_le_two_pow
  simp only [Format.minExponent, Format.exponentBias, Format.mantissaBits]
  push_cast [h1]
  ring

/-! ## The constants of the standard model -/

/-- The unit roundoff `2⁻ᵖ` of the format, `p = spec.mantissaBits`: correct rounding of a real `w`
to a normal float errs by at most `unitRoundoff * |w|`. -/
noncomputable def unitRoundoff (spec : Format) : ℝ := 2 ^ (-(spec.mantissaBits : ℤ))

/-- The underflow bound, half the smallest subnormal `2^minExponent`: the absolute error of
correct rounding in the subnormal range. -/
noncomputable def underflowBound (spec : Format) : ℝ := 2 ^ spec.minExponent / 2

theorem unitRoundoff_pos (spec : Format) : 0 < spec.unitRoundoff := by
  unfold unitRoundoff; positivity

theorem underflowBound_pos (spec : Format) : 0 < spec.underflowBound := by
  unfold underflowBound; positivity

theorem unitRoundoff_nonneg (spec : Format) : 0 ≤ spec.unitRoundoff := spec.unitRoundoff_pos.le

theorem underflowBound_nonneg (spec : Format) : 0 ≤ spec.underflowBound :=
  spec.underflowBound_pos.le

/-- The largest exponent `e` of a canonical float `m · 2^e` that does not overflow: the biased
exponent `e + bias + (p - 1)` stays below the all-ones pattern (`FitsExponentRange`). `971` for
`binary64`, `104` for `binary32`. -/
def maxExponent (spec : Format) : ℤ :=
  ((2 ^ spec.exponentBits : ℕ) : ℤ) - 2 - spec.exponentBias - spec.mantissaBitsWithoutImplicit

/-- The largest finite value `(2^p - 1) · 2^maxExponent` of the format. -/
noncomputable def maxFinite (spec : Format) : ℝ := (2 ^ spec.mantissaBits - 1) * 2 ^ spec.maxExponent

theorem minExponent_le_maxExponent (spec : Format) : spec.minExponent ≤ spec.maxExponent := by
  have := spec.he
  have h4 : 4 ≤ 2 ^ spec.exponentBits := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this
  have h := minExponent_eq spec
  unfold maxExponent
  omega

open Mathlib.Meta.Positivity Qq in
/-- `positivity` knows that the unit roundoff is positive. -/
@[positivity Format.unitRoundoff _]
meta def evalUnitRoundoff : PositivityExt where
  eval {u α} _zα pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      match u, α, e with
      | 0, ~q(ℝ), ~q(Format.unitRoundoff $spec) =>
        assertInstancesCommute
        pure (.positive q(unitRoundoff_pos $spec))
      | _, _, _ => throwError "not Format.unitRoundoff"

open Mathlib.Meta.Positivity Qq in
/-- `positivity` knows that the underflow bound is positive. -/
@[positivity Format.underflowBound _]
meta def evalUnderflowBound : PositivityExt where
  eval {u α} _zα pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      match u, α, e with
      | 0, ~q(ℝ), ~q(Format.underflowBound $spec) =>
        assertInstancesCommute
        pure (.positive q(underflowBound_pos $spec))
      | _, _, _ => throwError "not Format.underflowBound"

/-- **The cut-off of decimal literals.** `UnpackedFloat.ofScientific` returns zero for a decimal
exponent beyond `2^exponentBits + 1` in absolute value; the error of that cut-off, at most
`2 · 10^-(2^exponentBits + 1)`, is below `underflowBound`. This holds for every format whose
mantissa has at most `2^exponentBits` bits, which includes `binary16`, `binary32`, `binary64` and
`binary128`; it fails for a format with, for example, two exponent bits and a thousand mantissa
bits, where the smallest subnormal is below `2 · 10^-5`. -/
theorem ofScientific_cutoff_le (spec : Format) (hp : spec.mantissaBits ≤ 2 ^ spec.exponentBits) :
    2 * (10 : ℝ) ^ (-((2 ^ spec.exponentBits : ℕ) + 1 : ℤ)) ≤ spec.underflowBound := by
  set N : ℕ := 2 ^ spec.exponentBits with hN
  have hhalf : 2 ^ (spec.exponentBits - 1) * 2 = N := by
    rw [hN, ← pow_succ]; congr 1; have := spec.he; omega
  have h2 : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by have := spec.he; omega)
  have hp2 := two_le_mantissaBits spec
  -- `minExponent = -t` with `t + 2 ≤ 3 (N + 1)`
  obtain ⟨t, ht⟩ : ∃ t : ℕ, spec.minExponent = -(t : ℤ) ∧ t + 2 ≤ 3 * (N + 1) := by
    refine ⟨2 ^ (spec.exponentBits - 1) + spec.mantissaBits - 3, ?_, by omega⟩
    unfold Format.minExponent
    push_cast [show 3 ≤ 2 ^ (spec.exponentBits - 1) + spec.mantissaBits by omega]
    ring
  obtain ⟨hmin, ht⟩ := ht
  have key : 2 ^ (t + 2) ≤ 10 ^ (N + 1) := by
    calc 2 ^ (t + 2) ≤ 2 ^ (3 * (N + 1)) := Nat.pow_le_pow_right (by norm_num) ht
      _ = 8 ^ (N + 1) := by rw [pow_mul]; norm_num
      _ ≤ 10 ^ (N + 1) := Nat.pow_le_pow_left (by norm_num) _
  have key' : (2 : ℝ) ^ (t + 2) ≤ 10 ^ (N + 1) := by exact_mod_cast key
  unfold underflowBound
  rw [hmin, show (-((N : ℕ) + 1 : ℤ)) = -((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast]
  have h10 : (0 : ℝ) < 10 ^ (N + 1) := by positivity
  have e1 : 2 * ((10 : ℝ) ^ (N + 1))⁻¹ = 2 / 10 ^ (N + 1) := (div_eq_mul_inv _ _).symm
  have e2 : ((2 : ℝ) ^ t)⁻¹ / 2 = 1 / 2 ^ (t + 1) := by rw [pow_succ]; field_simp
  rw [e1, e2, div_le_div_iff₀ h10 (by positivity)]
  have : 2 * (2 : ℝ) ^ (t + 1) = 2 ^ (t + 2) := by ring
  linarith

end Float.Model.Format
