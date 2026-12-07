/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Decimal literals as real numbers
-/

namespace NumLean

/-- The real value `m * 10 ^ (±e)` of the decimal literal `OfScientific.ofScientific m s e`
(negative exponent iff `s`). -/
noncomputable def scientificValue (m : ℕ) (s : Bool) (e : ℕ) : ℝ :=
  m * (10 : ℝ) ^ (if s then -(e : ℤ) else e)

/-- Decimal literals at `ℝ` are the real numbers `scientificValue m s e`. -/
theorem ofScientific_eq_scientificValue (m : ℕ) (s : Bool) (e : ℕ) :
    (OfScientific.ofScientific m s e : ℝ) = scientificValue m s e := by
  rw [← Rat.cast_ofScientific, scientificValue]
  cases s
  · rw [show (OfScientific.ofScientific m false e : ℚ) = Rat.ofScientific m false e from rfl,
      Rat.ofScientific_false_def]
    simp
  · rw [show (OfScientific.ofScientific m true e : ℚ) = Rat.ofScientific m true e from rfl,
      Rat.ofScientific_true_def, Rat.mkRat_eq_div]
    simp [zpow_neg, div_eq_mul_inv]

end NumLean
