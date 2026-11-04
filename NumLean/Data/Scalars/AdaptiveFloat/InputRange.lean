module

public import NumLean.Data.Scalars.AdaptiveFloat.Within
public import NumLean.Data.Scalars.IEEE.OfBits
@[expose] public section

/-!
# Valid inputs of the exact scalar

An `InputRange` is a grid exponent `g` and a magnitude exponent `U`. An input float `x` is valid for
it (`ValidInput`) when it is finite, `|x| ≤ 2 ^ U` and `x` is a multiple of `2 ^ g`. A valid input
is `AdaptiveFloat.Within U g` as an expansion (`within_ofFloat_of_validInput`), which is the
hypothesis of the graded exactness theorems.

* `InputRange.isValidInput r x`: the check in exact rational arithmetic (`isValidInput_iff`). Slow
  (`IEEEBinary.toRat`, a rational division): for validation and cold paths, like
  `AdaptiveFloat.isNonoverlapping`.
* `validInput_zero`, `validInput_of_two_zpow_le_abs`: every normal float with
  `2 ^ (g + p - 1) ≤ |x| ≤ 2 ^ U`, and zero, is valid (at `Float64`, `g = -190`, `U = 190`: every
  float with `2 ^ (-138) ≤ |x| ≤ 2 ^ 190`).
-/

namespace NumLean

open IEEEBinary

/-- The range of the inputs of the exact scalar: they are multiples of `2 ^ gridExp` of magnitude
at most `2 ^ magExp`. -/
structure InputRange where
  /-- the inputs are multiples of `2 ^ gridExp` -/
  gridExp : ℤ
  /-- the inputs have magnitude at most `2 ^ magExp` -/
  magExp : ℤ
  deriving DecidableEq, Repr

namespace InputRange

variable {F : Type} [ROps F] [IEEEBinary F]

/-- `x` is a valid input for `r`: finite, of magnitude at most `2 ^ r.magExp`, and a multiple of
`2 ^ r.gridExp`. -/
def ValidInput (r : InputRange) (x : F) : Prop :=
  ROps.IsFinite x ∧ |toReal x| ≤ 2 ^ r.magExp ∧ Rounding.OnGrid r.gridExp (toReal x)

/-- The check of `ValidInput` on the exact rational value of `x`. Slow (`IEEEBinary.toRat` and a
rational division): for validation and cold paths, never for a hot loop. -/
def isValidInput (r : InputRange) (x : F) : Bool :=
  ROps.isFinite x && decide (|IEEEBinary.toRat x| ≤ 2 ^ r.magExp) &&
    decide ((IEEEBinary.toRat x / 2 ^ r.gridExp).den = 1)

theorem isValidInput_iff {r : InputRange} {x : F} : r.isValidInput x = true ↔ r.ValidInput x := by
  unfold isValidInput ValidInput
  simp only [Bool.and_eq_true, decide_eq_true_eq, ROps.isFinite_eq_true_iff, and_assoc]
  refine and_congr_right fun hfin => ?_
  have hx : toReal x = ((IEEEBinary.toRat x : ℚ) : ℝ) := (IEEEBinary.cast_toRat x).symm
  rw [hx, Rounding.onGrid_cast_iff]
  refine and_congr_left fun _ => ?_
  rw [← Rat.cast_abs, ← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem validInput_zero {r : InputRange} : r.ValidInput (0 : F) :=
  ⟨isFinite_zero, by rw [toReal_zero, abs_zero]; positivity, by
    rw [toReal_zero]; exact Rounding.OnGrid.zero⟩

/-- A float of magnitude between `2 ^ (g + p - 1)` and `2 ^ U` is valid: a float of magnitude at
least `2 ^ E` is a multiple of `2 ^ (E + 1 - p)`. At `Float64` with `g = -190`, `U = 190` these are
the floats with `2 ^ (-138) ≤ |x| ≤ 2 ^ 190`. -/
theorem validInput_of_two_zpow_le_abs {r : InputRange} {x : F} (hx : ROps.IsFinite x)
    (hlo : (2 : ℝ) ^ (r.gridExp + precision F - 1) ≤ |toReal x|) (hhi : |toReal x| ≤ 2 ^ r.magExp) :
    r.ValidInput x := by
  refine ⟨hx, hhi, ?_⟩
  obtain ⟨K, hK⟩ := (isBinaryFloat_toReal x).exists_eq_int_mul_of_le_abs hlo
  refine ⟨K, ?_⟩
  rw [hK]
  congr 2
  ring

end InputRange

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- A valid input is `Within r.magExp r.gridExp` as an expansion. -/
theorem within_ofFloat_of_validInput {r : InputRange} {x : F} (h : r.ValidInput x) :
    Within r.magExp r.gridExp (ofFloat x) :=
  within_ofFloat h.1 h.2.1 h.2.2

end AdaptiveFloat

end NumLean
