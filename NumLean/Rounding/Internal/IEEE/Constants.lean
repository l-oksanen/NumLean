/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Mathlib.Rounding.Gamma

@[expose] public section

/-!
# The constants of an IEEE binary type

The exact values of `0`, `1`, `machinePrec`, `minSubnormal` and `two63`, the facts `unitRoundoff_eq`
and `underflowBound_eq`, and `gammaValid_two`.

It serves `Rounding/Instances.lean` (through `OfIEEEBinary.lean`).
-/

namespace NumLean

open Float.Model

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The value of the finite float `2 ^ k * 2 ^ e` with the positive sign. -/
theorem toReal_finite_two_pow (k : ℕ) (e : ℤ) (h : 0 < 2 ^ k) :
    (UnpackedFloat.finite .positive (2 ^ k) e h).toReal = 2 ^ ((k : ℤ) + e) := by
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [zpow_add₀ (by norm_num)]
  norm_num

theorem toReal_zero : toReal (0 : F) = 0 := by
  rw [toReal_def, unpack_zero]
  rfl

theorem isFinite_zero : ROps.IsFinite (0 : F) := by
  rw [isFinite_iff, unpack_zero]
  trivial

theorem isFinite_one : ROps.IsFinite (1 : F) := by
  rw [isFinite_iff, unpack_one]
  trivial

theorem toReal_one : toReal (1 : F) = 1 := by
  have hp := Format.two_le_mantissaBits (format F)
  rw [toReal_def, unpack_one, toReal_finite_two_pow]
  rw [show (((format F).mantissaBits - 1 : ℕ) : ℤ) + (1 - ((format F).mantissaBits : ℤ)) = 0 by
    omega]
  norm_num

theorem toReal_machinePrec :
    toReal (ROps.machinePrec : F) = 2 ^ (1 - ((format F).mantissaBits : ℤ)) := by
  have hp := Format.two_le_mantissaBits (format F)
  rw [toReal_def, unpack_machinePrec, toReal_finite_two_pow]
  congr 1
  omega

theorem toReal_minSubnormal :
    toReal (ROps.minSubnormal : F) = 2 ^ (format F).minExponent := by
  rw [toReal_def, unpack_minSubnormal]
  simp [UnpackedFloat.toReal, Sign.toReal]

theorem unitRoundoff_eq : unitRoundoff F = (format F).unitRoundoff := by
  rw [unitRoundoff, Format.unitRoundoff, toReal_machinePrec, div_eq_iff (by norm_num),
    ← zpow_add_one₀ (by norm_num)]
  congr 1
  omega

theorem underflowBound_eq : underflowBound F = (format F).underflowBound := by
  rw [underflowBound, Format.underflowBound, toReal_minSubnormal]

theorem unitRoundoff_pos : 0 < unitRoundoff F := by
  rw [unitRoundoff_eq]
  exact Format.unitRoundoff_pos _

theorem underflowBound_pos : 0 < underflowBound F := by
  rw [underflowBound_eq]
  exact Format.underflowBound_pos _

/-- `2 u < 1`: the side condition of `γ 2`, which complex multiplication needs. -/
theorem gammaValid_two : Rounding.GammaValid (unitRoundoff F) 2 := by
  have hp := Format.two_le_mantissaBits (format F)
  rw [Rounding.GammaValid, unitRoundoff_eq, Format.unitRoundoff]
  have h : (2 : ℝ) ^ (-((format F).mantissaBits : ℤ)) ≤ 2 ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  norm_num at h ⊢
  linarith

theorem isFinite_two63 : ROps.IsFinite (IEEEBinary.two63 : F) := by
  rw [isFinite_iff, unpack_two63]
  trivial

theorem toReal_two63 : toReal (IEEEBinary.two63 : F) = 2 ^ 63 := by
  have hp := Format.two_le_mantissaBits (format F)
  rw [toReal_def, unpack_two63, toReal_finite_two_pow]
  rw [show (((format F).mantissaBits - 1 : ℕ) : ℤ) + (64 - ((format F).mantissaBits : ℤ)) = 63 by
    omega]
  norm_num

end IEEEBinary

end NumLean
