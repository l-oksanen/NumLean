module

public import NumLean.Interfaces.Algebra.RCLike.Basic
public import NumLean.Mathlib.Rounding.Model

@[expose] public section

/-!
# The standard model of floating-point arithmetic for `ROps`

`LawfulRoundingROps R` states, for a scalar type `R` with operations `ROps R` and interpretation
`toReal : R → ℝ`, the facts that hold for **every IEEE-conforming evaluation** of the operations,
whatever the order of a computation and with or without FMA: the standard model of Higham,
*Accuracy and Stability of Numerical Algorithms*, §2.2, exact `neg`, `abs`, `max`, `min`,
comparisons, `floor`, `ceil`, `round` and `0 + a`, a correctly rounded `√`, correctly rounded
decimal literals and `π`.

`unitRoundoff R` is the relative error `u` of one rounding and `underflowBound R` the absolute
error `η` of `*` and `/` (and of `√` and literals) in the underflow range. They are defined from
the computable constants `machinePrec` and `minSubnormal` of `ROps`, so they are `0` at `ℝ`.
Finiteness is `ROps.isFinite x = true`.

The arithmetic laws are the single field `LawfulRoundingROps.isRoundingModel`, the hypothesis
structure `Rounding.IsRoundingModel` that the toolkit in `NumLean/Mathlib/Rounding/` is stated
against; its fields are theorems of `LawfulRoundingROps` under their old names.
-/

namespace NumLean

universe u

/-- The unit roundoff `u` of `R`: half the machine epsilon `machinePrec` (`2⁻⁵³` for `Float`, `0`
for `ℝ`). One rounded operation has relative error at most `u`. -/
noncomputable def unitRoundoff (R : Type u) [ROps R] [ToReal R] : ℝ :=
  toReal (ROps.machinePrec (R := R)) / 2

/-- The underflow bound `η` of `R`: half the smallest positive subnormal `minSubnormal`. Products,
quotients, square roots and literals have an absolute error of at most `η` on top of the relative
error `u` (`0` for `ℝ`). -/
noncomputable def underflowBound (R : Type u) [ROps R] [ToReal R] : ℝ :=
  toReal (ROps.minSubnormal (R := R)) / 2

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

/-- The standard model of floating-point arithmetic (Higham §2.2) for `R`, read through `toReal`,
for every IEEE-conforming evaluation (no assumption on the order of operations or on FMA).

Write `u` for `unitRoundoff R`, `η` for `underflowBound R` and `F x` for `ROps.isFinite x = true`.
Each basic operation returns the exact result up to the relative error `u`; `*`, `/`, `√` and
literals have the extra absolute error `η` (underflow); `+` and `-` are exact in the underflow
range, so they have no `η`. All bounds are conditional on the result being finite, and non-finite
values propagate through `+ - *` (`isFinite_add`, …). `neg`, `abs`, `max`, `min`, `≤`, `<`,
`floor`, `ceil`, `round` and `0 + a` are exact.

`toReal` is a parameter of the class, not a parent, so that it is shared with the exact laws
(`LawfulROps`) without a diamond. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingROps (R : Type u) [ROps R] [ToReal R] : Prop where
  /-- The arithmetic laws as the hypothesis structure `Rounding.IsRoundingModel` that the toolkit in
  `NumLean/Mathlib/Rounding/` is stated against: `u = unitRoundoff R` and `η = underflowBound R`
  are nonnegative, non-finite values propagate through `+ - *`, the standard model for `+ - * /`,
  and `0 + a` is exact. Its fields are re-exported below under their names (`add_error_le`, …). -/
  isRoundingModel : Rounding.IsRoundingModel (toReal : R → ℝ) (fun x => ROps.isFinite x = true)
    (unitRoundoff R) (underflowBound R)
  -- square root
  isFinite_sqrt {a : R} : ROps.isFinite (ROps.sqrt a) = true → ROps.isFinite a = true
  sqrt_error_le {a : R} : ROps.isFinite (ROps.sqrt a) = true →
    |toReal (ROps.sqrt a) - Real.sqrt (toReal a)| ≤
      unitRoundoff R * Real.sqrt (toReal a) + underflowBound R
  -- exact operations
  /-- `1` is interpreted as `1`. -/
  toReal_one : toReal (1 : R) = 1
  isFinite_neg {a : R} : ROps.isFinite (-a) = ROps.isFinite a
  neg_exact {a : R} : ROps.isFinite a = true → toReal (-a) = -toReal a
  isFinite_abs {a : R} : ROps.isFinite (ROps.abs a) = ROps.isFinite a
  abs_exact {a : R} : ROps.isFinite a = true → toReal (ROps.abs a) = |toReal a|
  le_iff_toReal_le {a b : R} : ROps.isFinite a = true → ROps.isFinite b = true →
    (a ≤ b ↔ toReal a ≤ toReal b)
  lt_iff_toReal_lt {a b : R} : ROps.isFinite a = true → ROps.isFinite b = true →
    (a < b ↔ toReal a < toReal b)
  isFinite_max {a b : R} : ROps.isFinite a = true → ROps.isFinite b = true →
    ROps.isFinite (ROps.max a b) = true
  max_exact {a b : R} : ROps.isFinite a = true → ROps.isFinite b = true →
    toReal (ROps.max a b) = max (toReal a) (toReal b)
  isFinite_min {a b : R} : ROps.isFinite a = true → ROps.isFinite b = true →
    ROps.isFinite (ROps.min a b) = true
  min_exact {a b : R} : ROps.isFinite a = true → ROps.isFinite b = true →
    toReal (ROps.min a b) = min (toReal a) (toReal b)
  -- the rounding family
  isFinite_floor {x : R} : ROps.isFinite (ROps.floor x) = ROps.isFinite x
  floor_exact {x : R} : ROps.isFinite x = true → toReal (ROps.floor x) = (⌊toReal x⌋ : ℝ)
  isFinite_ceil {x : R} : ROps.isFinite (ROps.ceil x) = ROps.isFinite x
  ceil_exact {x : R} : ROps.isFinite x = true → toReal (ROps.ceil x) = (⌈toReal x⌉ : ℝ)
  isFinite_round {x : R} : ROps.isFinite (ROps.round x) = ROps.isFinite x
  round_exact {x : R} : ROps.isFinite x = true →
    toReal (ROps.round x) = (realRound (toReal x) : ℝ)
  /-- The fractional part `x - floor x` is computed exactly for `x ≥ 0`. The hypothesis
  `0 ≤ toReal x` is needed: for a tiny negative `x` such as `-2⁻⁶⁰`, `floor x = -1` and the exact
  `x - floor x = 1 - 2⁻⁶⁰` rounds to `1`. Clamped interpolation coordinates are `≥ 0`. -/
  sub_floor_exact {x : R} : ROps.isFinite x = true → 0 ≤ toReal x →
    toReal (x - ROps.floor x) = toReal x - (⌊toReal x⌋ : ℝ)
  floorInt_exact {x : R} : ROps.isFinite x = true → ROps.floorInt x = ⌊toReal x⌋
  cellIndex_exact {x : R} {n : ℕ} : ROps.isFinite x = true →
    (((ROps.cellIndex x n : Fin (n + 1)) : ℕ) : ℤ) = max 0 (min ⌊toReal x⌋ (n : ℤ))
  cellIndex_of_isNaN {x : R} {n : ℕ} : ROps.isNaN x = true →
    ((ROps.cellIndex x n : Fin (n + 1)) : ℕ) = 0
  -- literals and `π`
  ofScientific_error_le {m : ℕ} {s : Bool} {e : ℕ} :
    ROps.isFinite (OfScientific.ofScientific m s e : R) = true →
    |toReal (OfScientific.ofScientific m s e : R) - scientificValue m s e| ≤
      unitRoundoff R * |scientificValue m s e| + underflowBound R
  isFinite_pi : ROps.isFinite (ROps.pi : R) = true
  pi_error_le : |toReal (ROps.pi : R) - Real.pi| ≤ unitRoundoff R * Real.pi

namespace LawfulRoundingROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulRoundingROps R]

theorem unitRoundoff_nonneg : 0 ≤ unitRoundoff R := isRoundingModel.u_nonneg

theorem underflowBound_nonneg : 0 ≤ underflowBound R := isRoundingModel.η_nonneg

omit [LawfulRoundingROps R] in
theorem toReal_machinePrec :
    toReal (ROps.machinePrec (R := R)) = 2 * unitRoundoff R := by
  unfold unitRoundoff
  ring

theorem isFinite_add {a b : R} :
    ROps.isFinite (a + b) = true → ROps.isFinite a = true ∧ ROps.isFinite b = true :=
  isRoundingModel.isFinite_add

theorem isFinite_sub {a b : R} :
    ROps.isFinite (a - b) = true → ROps.isFinite a = true ∧ ROps.isFinite b = true :=
  isRoundingModel.isFinite_sub

theorem isFinite_mul {a b : R} :
    ROps.isFinite (a * b) = true → ROps.isFinite a = true ∧ ROps.isFinite b = true :=
  isRoundingModel.isFinite_mul

theorem add_error_le {a b : R} : ROps.isFinite (a + b) = true →
    |toReal (a + b) - (toReal a + toReal b)| ≤ unitRoundoff R * |toReal a + toReal b| :=
  isRoundingModel.add_error_le

theorem sub_error_le {a b : R} : ROps.isFinite (a - b) = true →
    |toReal (a - b) - (toReal a - toReal b)| ≤ unitRoundoff R * |toReal a - toReal b| :=
  isRoundingModel.sub_error_le

theorem mul_error_le {a b : R} : ROps.isFinite (a * b) = true →
    |toReal (a * b) - toReal a * toReal b| ≤
      unitRoundoff R * |toReal a * toReal b| + underflowBound R :=
  isRoundingModel.mul_error_le

theorem div_error_le {a b : R} : ROps.isFinite a = true → ROps.isFinite b = true →
    ROps.isFinite (a / b) = true →
    |toReal (a / b) - toReal a / toReal b| ≤
      unitRoundoff R * |toReal a / toReal b| + underflowBound R :=
  isRoundingModel.div_error_le

theorem toReal_zero : toReal (0 : R) = 0 := isRoundingModel.toReal_zero

theorem zero_add_exact {a : R} :
    ROps.isFinite (0 + a) = true → toReal (0 + a) = toReal a :=
  isRoundingModel.zero_add_exact

theorem toReal_add_eq_mul_one_add {a b : R} (h : ROps.isFinite (a + b) = true) :
    ∃ δ, |δ| ≤ unitRoundoff R ∧ toReal (a + b) = (toReal a + toReal b) * (1 + δ) :=
  isRoundingModel.toReal_add_eq_mul_one_add h

theorem toReal_sub_eq_mul_one_add {a b : R} (h : ROps.isFinite (a - b) = true) :
    ∃ δ, |δ| ≤ unitRoundoff R ∧ toReal (a - b) = (toReal a - toReal b) * (1 + δ) :=
  isRoundingModel.toReal_sub_eq_mul_one_add h

theorem toReal_floor_le {x : R} (hx : ROps.isFinite x = true) :
    toReal (ROps.floor x) ≤ toReal x := by
  rw [floor_exact hx]
  exact Int.floor_le _

theorem toReal_lt_toReal_floor_add_one {x : R} (hx : ROps.isFinite x = true) :
    toReal x < toReal (ROps.floor x) + 1 := by
  rw [floor_exact hx]
  exact Int.lt_floor_add_one _

theorem toReal_sub_floor_nonneg {x : R} (hx : ROps.isFinite x = true) (h0 : 0 ≤ toReal x) :
    0 ≤ toReal (x - ROps.floor x) := by
  rw [sub_floor_exact hx h0]
  linarith [Int.floor_le (toReal x)]

theorem toReal_sub_floor_lt_one {x : R} (hx : ROps.isFinite x = true) (h0 : 0 ≤ toReal x) :
    toReal (x - ROps.floor x) < 1 := by
  rw [sub_floor_exact hx h0]
  linarith [Int.lt_floor_add_one (toReal x)]

end LawfulRoundingROps

end NumLean
