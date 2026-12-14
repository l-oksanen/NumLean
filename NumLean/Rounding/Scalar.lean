/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ROps
public import NumLean.Mathlib.Rounding.Model
public import NumLean.Mathlib.Data.Real.Scientific
public import NumLean.Mathlib.Rounding.Gamma
public import NumLean.Mathlib.Rounding.Loop
public import NumLean.Mathlib.Algebra.Star.StarIf

@[expose] public section

/-!
# Rounding laws of real and complex scalars

`LawfulRoundingROps R` states, for a scalar type `R` with operations `ROps R` and interpretation
`toReal : R → ℝ`, the facts that hold for **every IEEE-conforming evaluation** of the operations,
whatever the order of a computation and with or without FMA: the standard model of Higham,
*Accuracy and Stability of Numerical Algorithms*, §2.2, exact `neg`, `abs`, `max`, `min`,
comparisons, `floor`, `ceil`, `round` and `0 + a`, a correctly rounded `√`, correctly rounded
decimal literals and `π`. The fused multiply-add `ROps.fma a b c` is in the standard model too, as
`a * b + c` with one rounding (`isFinite_fma`, `fma_error_le`); the bounds of the folds built from
it are in `NumLean/Rounding/FusedLemmas.lean`.

`unitRoundoff R` is the relative error `u` of one rounding and `underflowBound R` the absolute
error `η` of `*` and `/` (and of `√` and literals) in the underflow range. They are defined from
the computable constants `machinePrec` and `minSubnormal` of `ROps`, so they are `0` at `ℝ`.
Finiteness is `ROps.IsFinite x`.

The arithmetic laws are the single field `LawfulRoundingROps.isRoundingModel`, the hypothesis
structure `Rounding.IsRoundingModel` that the toolkit in `NumLean/Mathlib/Rounding/` is stated
against; its fields are re-exported here as the theorems of `LawfulRoundingROps` that state the
standard model (`isFinite_add`, `add_error_le`, …).

`LawfulRoundingRCOps K` states the facts about a complex scalar type `K` over the real scalar `R`
that hold for every IEEE evaluation. Addition, conjugation and `0` act componentwise, exactly
(`re_add`, `im_add`, `re_star`, `im_star`, `re_zero`, `im_zero`, with default proofs
`by intros; rfl`). The class has no instance at a real scalar, where `im` is the constant `+0` and
`-(+0) = -0` would break `im_star`. Multiplication is stated as **bounds only**: the exact formula
`re (z * w) = re z * re w - im z * im w` would fix an evaluation without FMA. The bounds
`Rounding.gamma u 2 * (|ac| + |bd|) + 2 (1 + u) η` hold with or without FMA: an FMA evaluation errs
by at most `u|ac| + (2u + u²)|bd| + (2 + u) η`. The norm-form constants of the complex kernels are
named here: a complex product errs by at most `cmulRelErr R * ‖z̃‖ ‖w̃‖ + cmulAbsErr R`, and a loop of
`N` complex products by the underflow term `cdotAbsErr R N`.

Both classes state the small powers, `npow_two : x ^ 2 = x * x` and `npow_three : x ^ 3 = x * x * x`: equalities of
the computed values, in this order of the multiplications, not up to rounding. So a generic statement writes `x ^ 2`,
and its proof rewrites with `npow_two` and uses the law of the multiplication. There is no law for `n ≥ 4`, where the
floats call the C library's `pow`. The bounds are `npow_two_error_le`, `npow_three_error_le` in
`NumLean/Rounding/ScalarLemmas.lean`.

`AddZeroExact R`: a finite sum with an operand of value `0` has the value of the other operand.
It is not a law of `LawfulRoundingROps` (which has it for the literal `0` on the left only); it
holds for IEEE floats and for the exact models, and the bounds of padded reductions assume it.

The derived lemmas (nonnegativity of the constants, the floor and cell-index facts, the exact
model's `u = η = 0`, the componentwise loops of complex values) and the generic instance
`LawfulROps.toLawfulRoundingROps` are in `NumLean/Rounding/ScalarLemmas.lean`.
-/

namespace NumLean

universe u v

/-- The unit roundoff `u` of `R`: half the machine epsilon `machinePrec` (`2⁻⁵³` for `Float64`, `0`
for `ℝ`). One rounded operation has relative error at most `u`.

Irreducible: otherwise elaborating an inequality of reals such as
`(k : ℝ) * unitRoundoff Float < 1` evaluates the constant through the float model and runs out of
recursion depth (the operations of `ℝ` are not irreducible since Mathlib v4.36). Rewrite with the
lemmas `unitRoundoff_eq_two_zpow` of the scalar types instead. -/
@[irreducible] noncomputable def unitRoundoff (R : Type u) [ROps R] [ToReal R] : ℝ :=
  toReal (ROps.machinePrec (R := R)) / 2

/-- The underflow bound `η` of `R`: half the smallest positive subnormal `minSubnormal`. Products,
quotients, square roots and literals have an absolute error of at most `η` on top of the relative
error `u` (`0` for `ℝ`). Irreducible, like `unitRoundoff`. -/
@[irreducible] noncomputable def underflowBound (R : Type u) [ROps R] [ToReal R] : ℝ :=
  toReal (ROps.minSubnormal (R := R)) / 2

/-- The standard model of floating-point arithmetic (Higham §2.2) for `R`, read through `toReal`,
for every IEEE-conforming evaluation (no assumption on the order of operations or on FMA).

Write `u` for `unitRoundoff R`, `η` for `underflowBound R` and `F x` for `ROps.IsFinite x`.
Each basic operation returns the exact result up to the relative error `u`; `*`, `/`, `√`, `fma`
and literals have the extra absolute error `η` (underflow); `+` and `-` are exact in the underflow
range, so they have no `η`. All bounds are conditional on the result being finite, and non-finite
values propagate through `+ - *` (`isFinite_add`, …). `neg`, `abs`, `max`, `min`, `≤`, `<`,
`floor`, `ceil`, `round` and `0 + a` are exact. Literals (`ofScientific_error_le`), `Nat.cast`
(`natCast_error_le`) and `π` are within the standard model.

`toReal` is a parameter of the class, not a parent, so that it is shared with the exact laws
(`LawfulROps`) without a diamond. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingROps (R : Type u) [ROps R] [ToReal R] : Prop where
  /-- The arithmetic laws as the hypothesis structure `Rounding.IsRoundingModel` that the toolkit in
  `NumLean/Mathlib/Rounding/` is stated against: `u = unitRoundoff R` and `η = underflowBound R`
  are nonnegative, non-finite values propagate through `+ - *`, the standard model for `+ - * /`,
  and `0 + a` is exact. Its fields are re-exported below under their names (`add_error_le`, …). -/
  isRoundingModel : Rounding.IsRoundingModel (toReal : R → ℝ) (ROps.IsFinite ·)
    (unitRoundoff R) (underflowBound R)
  -- square root
  isFinite_sqrt {a : R} : ROps.IsFinite (ROps.sqrt a) → ROps.IsFinite a
  sqrt_error_le {a : R} : ROps.IsFinite (ROps.sqrt a) →
    |toReal (ROps.sqrt a) - Real.sqrt (toReal a)| ≤
      unitRoundoff R * Real.sqrt (toReal a) + underflowBound R
  -- fused multiply-add
  /-- Non-finite values propagate through `fma`: a finite `fma a b c` has finite operands. -/
  isFinite_fma {a b c : R} : ROps.IsFinite (ROps.fma a b c) →
    ROps.IsFinite a ∧ ROps.IsFinite b ∧ ROps.IsFinite c
  /-- The standard model for `fma`: `a * b + c` with **one** rounding, and the underflow term `η` of
  `*` (the exact `a * b + c` need not be on the grid in the underflow range, unlike a sum of two
  floats). -/
  fma_error_le {a b c : R} : ROps.IsFinite (ROps.fma a b c) →
    |toReal (ROps.fma a b c) - (toReal a * toReal b + toReal c)| ≤
      unitRoundoff R * |toReal a * toReal b + toReal c| + underflowBound R
  -- small powers
  /-- The square is the product it computes (`Float64.powNat`): one rounding. -/
  npow_two : ∀ x : R, x ^ 2 = x * x
  /-- The cube is the products it computes, in this order: two roundings. -/
  npow_three : ∀ x : R, x ^ 3 = x * x * x
  -- exact operations
  /-- `1` is interpreted as `1`. -/
  toReal_one : toReal (1 : R) = 1
  isFinite_neg {a : R} : ROps.IsFinite (-a) ↔ ROps.IsFinite a
  toReal_neg {a : R} : ROps.IsFinite a → toReal (-a) = -toReal a
  /-- `star` is the identity on a real scalar. -/
  star_eq : ∀ x : R, star x = x
  isFinite_abs {a : R} : ROps.IsFinite (ROps.abs a) ↔ ROps.IsFinite a
  toReal_abs {a : R} : ROps.IsFinite a → toReal (ROps.abs a) = |toReal a|
  le_iff_toReal_le {a b : R} : ROps.IsFinite a → ROps.IsFinite b →
    (a ≤ b ↔ toReal a ≤ toReal b)
  lt_iff_toReal_lt {a b : R} : ROps.IsFinite a → ROps.IsFinite b →
    (a < b ↔ toReal a < toReal b)
  isFinite_max {a b : R} : ROps.IsFinite a → ROps.IsFinite b →
    ROps.IsFinite (ROps.max a b)
  toReal_max {a b : R} : ROps.IsFinite a → ROps.IsFinite b →
    toReal (ROps.max a b) = max (toReal a) (toReal b)
  isFinite_min {a b : R} : ROps.IsFinite a → ROps.IsFinite b →
    ROps.IsFinite (ROps.min a b)
  toReal_min {a b : R} : ROps.IsFinite a → ROps.IsFinite b →
    toReal (ROps.min a b) = min (toReal a) (toReal b)
  -- the rounding family
  isFinite_floor {x : R} : ROps.IsFinite (ROps.floor x) ↔ ROps.IsFinite x
  toReal_floor {x : R} : ROps.IsFinite x → toReal (ROps.floor x) = (⌊toReal x⌋ : ℝ)
  isFinite_ceil {x : R} : ROps.IsFinite (ROps.ceil x) ↔ ROps.IsFinite x
  toReal_ceil {x : R} : ROps.IsFinite x → toReal (ROps.ceil x) = (⌈toReal x⌉ : ℝ)
  isFinite_round {x : R} : ROps.IsFinite (ROps.round x) ↔ ROps.IsFinite x
  toReal_round {x : R} : ROps.IsFinite x →
    toReal (ROps.round x) = (realRound (toReal x) : ℝ)
  /-- The fractional part `x - floor x` is computed exactly for `x ≥ 0`. The hypothesis
  `0 ≤ toReal x` is needed: for a tiny negative `x` such as `-2⁻⁶⁰`, `floor x = -1` and the exact
  `x - floor x = 1 - 2⁻⁶⁰` rounds to `1`. Clamped interpolation coordinates are `≥ 0`. -/
  toReal_sub_floor {x : R} : ROps.IsFinite x → 0 ≤ toReal x →
    toReal (x - ROps.floor x) = toReal x - (⌊toReal x⌋ : ℝ)
  floorInt_eq {x : R} : ROps.IsFinite x → ROps.floorInt x = ⌊toReal x⌋
  cellIndex_eq {x : R} {n : ℕ} : ROps.IsFinite x →
    (((ROps.cellIndex x n : Fin (n + 1)) : ℕ) : ℤ) = max 0 (min ⌊toReal x⌋ (n : ℤ))
  cellIndex_of_isNaN {x : R} {n : ℕ} : ROps.isNaN x = true →
    ((ROps.cellIndex x n : Fin (n + 1)) : ℕ) = 0
  -- literals and `π`
  ofScientific_error_le {m : ℕ} {s : Bool} {e : ℕ} :
    ROps.IsFinite (OfScientific.ofScientific m s e : R) →
    |toReal (OfScientific.ofScientific m s e : R) - scientificValue m s e| ≤
      unitRoundoff R * |scientificValue m s e| + underflowBound R
  /-- A finite `Nat.cast` is within the standard model of `n`, like a literal (the literal `2` is
  `Nat.cast 2`, by `instOfNatAtLeastTwo`). Finiteness of `(n : R)` is a hypothesis, as for
  `ofScientific_error_le`. -/
  natCast_error_le {n : ℕ} : ROps.IsFinite (n : R) →
    |toReal (n : R) - n| ≤ unitRoundoff R * n + underflowBound R
  isFinite_pi : ROps.IsFinite (ROps.pi : R)
  pi_error_le : |toReal (ROps.pi : R) - Real.pi| ≤ unitRoundoff R * Real.pi

namespace LawfulRoundingROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulRoundingROps R]

theorem isFinite_add {a b : R} :
    ROps.IsFinite (a + b) → ROps.IsFinite a ∧ ROps.IsFinite b :=
  isRoundingModel.isFinite_add

theorem isFinite_sub {a b : R} :
    ROps.IsFinite (a - b) → ROps.IsFinite a ∧ ROps.IsFinite b :=
  isRoundingModel.isFinite_sub

theorem isFinite_mul {a b : R} :
    ROps.IsFinite (a * b) → ROps.IsFinite a ∧ ROps.IsFinite b :=
  isRoundingModel.isFinite_mul

theorem add_error_le {a b : R} : ROps.IsFinite (a + b) →
    |toReal (a + b) - (toReal a + toReal b)| ≤ unitRoundoff R * |toReal a + toReal b| :=
  isRoundingModel.add_error_le

theorem sub_error_le {a b : R} : ROps.IsFinite (a - b) →
    |toReal (a - b) - (toReal a - toReal b)| ≤ unitRoundoff R * |toReal a - toReal b| :=
  isRoundingModel.sub_error_le

theorem mul_error_le {a b : R} : ROps.IsFinite (a * b) →
    |toReal (a * b) - toReal a * toReal b| ≤
      unitRoundoff R * |toReal a * toReal b| + underflowBound R :=
  isRoundingModel.mul_error_le

theorem div_error_le {a b : R} : ROps.IsFinite a → ROps.IsFinite b →
    ROps.IsFinite (a / b) →
    |toReal (a / b) - toReal a / toReal b| ≤
      unitRoundoff R * |toReal a / toReal b| + underflowBound R :=
  isRoundingModel.div_error_le

theorem toReal_zero : toReal (0 : R) = 0 := isRoundingModel.toReal_zero

theorem toReal_zero_add {a : R} :
    ROps.IsFinite (0 + a) → toReal (0 + a) = toReal a :=
  isRoundingModel.toReal_zero_add

theorem toReal_add_eq_mul_one_add {a b : R} (h : ROps.IsFinite (a + b)) :
    ∃ δ, |δ| ≤ unitRoundoff R ∧ toReal (a + b) = (toReal a + toReal b) * (1 + δ) :=
  isRoundingModel.toReal_add_eq_mul_one_add h

theorem toReal_sub_eq_mul_one_add {a b : R} (h : ROps.IsFinite (a - b)) :
    ∃ δ, |δ| ≤ unitRoundoff R ∧ toReal (a - b) = (toReal a - toReal b) * (1 + δ) :=
  isRoundingModel.toReal_sub_eq_mul_one_add h

end LawfulRoundingROps

/-- **Adding a zero is exact**: a finite sum `a + b` with an operand of value `0` has the value of
the other operand. It holds for IEEE floats (`x + ±0 = x`, and `±0 + ±0` is a zero:
`AddZeroExact.of_ieeeBinary`, `NumLean/Rounding/ScalarInstances.lean`) and wherever every addition
is exact (`AddZeroExact.of_unitRoundoff_eq_zero`, `NumLean/Rounding/ScalarLemmas.lean`).
`LawfulRoundingROps` has it for the literal `0` on the left only (`toReal_zero_add`). It is the
hypothesis of the rounding bounds of a padded reduction, which adds zeros where there are fewer
entries than lanes (the kernels of `NumLean/Kernel/`). -/
def AddZeroExact (R : Type u) [ROps R] [ToReal R] : Prop :=
  ∀ a b : R, ROps.IsFinite (a + b) →
    (toReal a = 0 → toReal (a + b) = toReal b) ∧ (toReal b = 0 → toReal (a + b) = toReal a)

/-- The rounding laws of complex multiplication on a complex scalar `K` over `R`, componentwise
through `re`/`im`: finiteness of the parts and the error bounds of `re (z * w)` and `im (z * w)`,
with `z = a + b i`, `w = c + d i`. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingRCOps {R : outParam (Type u)} (K : Type v) [ROps R] [ToReal R]
    [RCOps R K] : Prop where
  re_zero : RCOps.re (0 : K) = 0 := by intros; rfl
  im_zero : RCOps.im (0 : K) = 0 := by intros; rfl
  re_add : ∀ z w : K, RCOps.re (z + w) = RCOps.re z + RCOps.re w := by intros; rfl
  im_add : ∀ z w : K, RCOps.im (z + w) = RCOps.im z + RCOps.im w := by intros; rfl
  re_star : ∀ z : K, RCOps.re (star z) = RCOps.re z := by intros; rfl
  im_star : ∀ z : K, RCOps.im (star z) = -RCOps.im z := by intros; rfl
  /-- The square is the product it computes (`Complex64.powNat`). -/
  npow_two : ∀ z : K, z ^ 2 = z * z
  /-- The cube is the products it computes, in this order. -/
  npow_three : ∀ z : K, z ^ 3 = z * z * z
  isFinite_of_isFinite_re_mul : ∀ z w : K, ROps.IsFinite (RCOps.re (z * w)) →
    RCOps.IsFinite z ∧ RCOps.IsFinite w
  isFinite_of_isFinite_im_mul : ∀ z w : K, ROps.IsFinite (RCOps.im (z * w)) →
    RCOps.IsFinite z ∧ RCOps.IsFinite w
  /-- `|fl(ac - bd) - (ac - bd)| ≤ γ 2 (|ac| + |bd|) + 2 (1 + u) η`. -/
  re_mul_error_le : ∀ z w : K,
    let a := toReal (RCOps.re z)
    let b := toReal (RCOps.im z)
    let c := toReal (RCOps.re w)
    let d := toReal (RCOps.im w)
    let u := unitRoundoff R
    let η := underflowBound R
    ROps.IsFinite (RCOps.re (z * w)) →
    |toReal (RCOps.re (z * w)) - (a * c - b * d)| ≤
      Rounding.gamma u 2 * (|a * c| + |b * d|) + 2 * (1 + u) * η
  /-- `|fl(ad + bc) - (ad + bc)| ≤ γ 2 (|ad| + |bc|) + 2 (1 + u) η`. -/
  im_mul_error_le : ∀ z w : K,
    let a := toReal (RCOps.re z)
    let b := toReal (RCOps.im z)
    let c := toReal (RCOps.re w)
    let d := toReal (RCOps.im w)
    let u := unitRoundoff R
    let η := underflowBound R
    ROps.IsFinite (RCOps.im (z * w)) →
    |toReal (RCOps.im (z * w)) - (a * d + b * c)| ≤
      Rounding.gamma u 2 * (|a * d| + |b * c|) + 2 * (1 + u) * η

section Constants

variable (R : Type u) [ROps R] [ToReal R]

/-- `μ = √2 γ 2`: the relative error of a complex product in norm. -/
noncomputable def cmulRelErr : ℝ := Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2

/-- `κ = √2 (2 (1 + u) η)`: the absolute (underflow) error of a complex product in norm. -/
noncomputable def cmulAbsErr : ℝ := Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)

/-- `√2 (1 + γ(N-1)) N (2 (1 + u) η)`: the underflow term of a loop of `N` complex products, the
real `loopUnderflow` with the componentwise product error `2 (1 + u) η`, in norm. -/
noncomputable def cdotAbsErr (N : ℕ) : ℝ :=
  Real.sqrt 2 *
    Rounding.loopUnderflow (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R) N

end Constants

end NumLean
