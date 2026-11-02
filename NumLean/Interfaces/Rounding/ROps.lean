module

public import NumLean.Interfaces.Algebra.RCLike.Basic
public import NumLean.Mathlib.Analysis.SpecialFunctions.Sqrt
public import NumLean.Mathlib.Rounding.Kernels
public import NumLean.Mathlib.Rounding.Model
public import NumLean.Mathlib.Data.Real.Scientific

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
Finiteness is `ROps.IsFinite x`.

The arithmetic laws are the single field `LawfulRoundingROps.isRoundingModel`, the hypothesis
structure `Rounding.IsRoundingModel` that the toolkit in `NumLean/Mathlib/Rounding/` is stated
against; its fields are theorems of `LawfulRoundingROps`.
-/

namespace NumLean

universe u

/-- The unit roundoff `u` of `R`: half the machine epsilon `machinePrec` (`2⁻⁵³` for `Float64`, `0`
for `ℝ`). One rounded operation has relative error at most `u`. -/
noncomputable def unitRoundoff (R : Type u) [ROps R] [ToReal R] : ℝ :=
  toReal (ROps.machinePrec (R := R)) / 2

/-- The underflow bound `η` of `R`: half the smallest positive subnormal `minSubnormal`. Products,
quotients, square roots and literals have an absolute error of at most `η` on top of the relative
error `u` (`0` for `ℝ`). -/
noncomputable def underflowBound (R : Type u) [ROps R] [ToReal R] : ℝ :=
  toReal (ROps.minSubnormal (R := R)) / 2

/-- The standard model of floating-point arithmetic (Higham §2.2) for `R`, read through `toReal`,
for every IEEE-conforming evaluation (no assumption on the order of operations or on FMA).

Write `u` for `unitRoundoff R`, `η` for `underflowBound R` and `F x` for `ROps.IsFinite x`.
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
  isRoundingModel : Rounding.IsRoundingModel (toReal : R → ℝ) (ROps.IsFinite ·)
    (unitRoundoff R) (underflowBound R)
  -- square root
  isFinite_sqrt {a : R} : ROps.IsFinite (ROps.sqrt a) → ROps.IsFinite a
  sqrt_error_le {a : R} : ROps.IsFinite (ROps.sqrt a) →
    |toReal (ROps.sqrt a) - Real.sqrt (toReal a)| ≤
      unitRoundoff R * Real.sqrt (toReal a) + underflowBound R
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
  isFinite_pi : ROps.IsFinite (ROps.pi : R)
  pi_error_le : |toReal (ROps.pi : R) - Real.pi| ≤ unitRoundoff R * Real.pi

namespace LawfulRoundingROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulRoundingROps R]

theorem unitRoundoff_nonneg : 0 ≤ unitRoundoff R := isRoundingModel.u_nonneg

theorem underflowBound_nonneg : 0 ≤ underflowBound R := isRoundingModel.η_nonneg

/-- `γ_n` is nonnegative once `n u < 1`. -/
theorem gamma_nonneg {n : ℕ} (hn : Rounding.GammaValid (unitRoundoff R) n) :
    0 ≤ Rounding.gamma (unitRoundoff R) n :=
  Rounding.gamma_nonneg unitRoundoff_nonneg hn

/-- The underflow term of one `gemv`/`gemm` entry at `α = 1` over `N` terms is nonnegative once
`n u < 1` for an `n` with `N ≤ n + 1`. -/
theorem gemvUnderflow_nonneg {N n : ℕ} (hn : Rounding.GammaValid (unitRoundoff R) n)
    (hNn : N - 1 ≤ n) :
    0 ≤ Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) N 1 :=
  Rounding.gemvUnderflow_nonneg unitRoundoff_nonneg underflowBound_nonneg zero_le_one
    (Rounding.GammaValid.mono unitRoundoff_nonneg hNn hn)

omit [LawfulRoundingROps R] in
theorem toReal_machinePrec :
    toReal (ROps.machinePrec (R := R)) = 2 * unitRoundoff R := by
  unfold unitRoundoff
  ring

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

theorem toReal_floor_le {x : R} (hx : ROps.IsFinite x) :
    toReal (ROps.floor x) ≤ toReal x := by
  rw [toReal_floor hx]
  exact Int.floor_le _

theorem toReal_lt_toReal_floor_add_one {x : R} (hx : ROps.IsFinite x) :
    toReal x < toReal (ROps.floor x) + 1 := by
  rw [toReal_floor hx]
  exact Int.lt_floor_add_one _

theorem toReal_sub_floor_nonneg {x : R} (hx : ROps.IsFinite x) (h0 : 0 ≤ toReal x) :
    0 ≤ toReal (x - ROps.floor x) := by
  rw [toReal_sub_floor hx h0]
  linarith [Int.floor_le (toReal x)]

theorem toReal_sub_floor_lt_one {x : R} (hx : ROps.IsFinite x) (h0 : 0 ≤ toReal x) :
    toReal (x - ROps.floor x) < 1 := by
  rw [toReal_sub_floor hx h0]
  linarith [Int.lt_floor_add_one (toReal x)]

/-- For finite `x` the computed cell index is the real one: the clamped `⌊toReal x⌋₊`. -/
theorem cellIndex_eq_clamp_floor {x : R} {n : ℕ} (hx : ROps.IsFinite x) :
    ROps.cellIndex x n = Fin.clamp ⌊toReal x⌋₊ n := by
  apply Fin.ext
  have h := cellIndex_eq (n := n) hx
  rw [Fin.coe_clamp, ← Int.floor_toNat]
  omega

/-- **Square root of a perturbed sum.** If the correctly rounded `√s` is finite and
`|s̃ - s₀| ≤ γ s₀ + D` (`s̃ = toReal s`), then
`|√̃s - √s₀| ≤ ((1 + u)(1 + 2 γ) - 1) √s₀ + (1 + u) √(2 D) + η`. It is the shared tail of the
bounds of `rnorm`, where `s` is the computed sum of squares and `s₀` the exact one. -/
theorem toReal_sqrt_sub_sqrt_le {s : R} {s₀ γ D : ℝ} (hs₀ : 0 ≤ s₀) (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    (hfin : ROps.IsFinite (ROps.sqrt s)) (h : |toReal s - s₀| ≤ γ * s₀ + D) :
    let u := unitRoundoff R
    let η := underflowBound R
    |toReal (ROps.sqrt s) - Real.sqrt s₀| ≤
      ((1 + u) * (1 + 2 * γ) - 1) * Real.sqrt s₀ + (1 + u) * Real.sqrt (2 * D) + η := by
  intro u η
  have hu : 0 ≤ u := unitRoundoff_nonneg
  have hsq := sqrt_error_le hfin
  have hp := Real.abs_sqrt_sub_sqrt_le_of_perturb _ s₀ _ _ hs₀ hγ hD h
  set E := 2 * γ * Real.sqrt s₀ + Real.sqrt (2 * D)
  set t := toReal s
  have hss : Real.sqrt t ≤ Real.sqrt s₀ + E := by
    have := (abs_le.mp hp).2; linarith
  have htri : |toReal (ROps.sqrt s) - Real.sqrt s₀|
      ≤ |toReal (ROps.sqrt s) - Real.sqrt t| + |Real.sqrt t - Real.sqrt s₀| :=
    abs_sub_le _ _ _
  have : u * Real.sqrt t ≤ u * (Real.sqrt s₀ + E) := mul_le_mul_of_nonneg_left hss hu
  nlinarith

end LawfulRoundingROps

namespace LawfulROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulROps R]

theorem unitRoundoff_eq_zero : unitRoundoff R = 0 := by
  rw [unitRoundoff, toReal_machinePrec, zero_div]

theorem underflowBound_eq_zero : underflowBound R = 0 := by
  rw [underflowBound, toReal_minSubnormal, zero_div]

open scoped Bridge in
open Interfaces.Algebra in
/-- Decimal literals are exact in the exact model. -/
theorem toReal_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    toReal (OfScientific.ofScientific m s e : R) = scientificValue m s e := by
  rw [← ofScientific_eq_scientificValue, LawfulFieldOps.ofScientific_def]
  exact map_nnratCast (toRealHom (R := R)) _


/-- The order of `R` is the order of `ℝ` through `toReal`: from the componentwise order of
`LawfulRCOps` (`le_iff_re_im`) with `re x = x` and `im x = 0`. -/
private theorem order_iff_toReal_order (x y : R) :
    (x ≤ y ↔ toReal x ≤ toReal y) ∧ (x < y ↔ toReal x < toReal y) := by
  have hle : ∀ a b : R, a ≤ b ↔ toReal a ≤ toReal b := fun a b => by
    change RCOps.le a b ↔ _
    rw [LawfulRCOps.le_iff_re_im, re_eq, re_eq, im_eq_zero, im_eq_zero]
    simp
  refine ⟨hle x y, ?_⟩
  change RCOps.lt x y ↔ _
  rw [LawfulRCOps.lt_iff_le_not_ge]
  exact (and_congr (hle x y) (not_congr (hle y x))).trans lt_iff_le_not_ge.symm

end LawfulROps

/-- The exact model is a rounding model with `u = η = 0`: every law of `LawfulRoundingROps` is the
corresponding exact law of `LawfulROps`, every value is finite. -/
instance (priority := low) LawfulROps.toLawfulRoundingROps {R : Type u} [ROps R] [ToReal R]
    [LawfulROps R] : LawfulRoundingROps R where
  isRoundingModel :=
    { u_nonneg := LawfulROps.unitRoundoff_eq_zero.ge
      η_nonneg := LawfulROps.underflowBound_eq_zero.ge
      isFinite_add _ := ⟨LawfulROps.isFinite _, LawfulROps.isFinite _⟩
      isFinite_sub _ := ⟨LawfulROps.isFinite _, LawfulROps.isFinite _⟩
      isFinite_mul _ := ⟨LawfulROps.isFinite _, LawfulROps.isFinite _⟩
      add_error_le _ := by
        simp [LawfulROps.unitRoundoff_eq_zero, LawfulRCOps.toReal_add (K := R)]
      sub_error_le _ := by
        simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.toReal_sub]
      mul_error_le _ := by
        simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero,
          LawfulROps.toReal_mul]
      div_error_le _ _ _ := by
        simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero,
          LawfulROps.toReal_div]
      toReal_zero := LawfulRCOps.toReal_zero (K := R)
      toReal_zero_add _ := by
        simp [LawfulRCOps.toReal_add (K := R), LawfulRCOps.toReal_zero (K := R)] }
  isFinite_sqrt _ := LawfulROps.isFinite _
  sqrt_error_le _ := by
    simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero,
      LawfulROps.toReal_sqrt]
  toReal_one := LawfulROps.toReal_one_eq
  isFinite_neg := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_neg _ := LawfulRCOps.toReal_neg (K := R) _
  star_eq := LawfulROps.star_eq
  isFinite_abs := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_abs _ := LawfulROps.toReal_abs _
  le_iff_toReal_le _ _ := (LawfulROps.order_iff_toReal_order _ _).1
  lt_iff_toReal_lt _ _ := (LawfulROps.order_iff_toReal_order _ _).2
  isFinite_max _ _ := LawfulROps.isFinite _
  toReal_max _ _ := LawfulROps.toReal_max _ _
  isFinite_min _ _ := LawfulROps.isFinite _
  toReal_min _ _ := LawfulROps.toReal_min _ _
  isFinite_floor := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_floor _ := LawfulROps.toReal_floor _
  isFinite_ceil := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_ceil _ := LawfulROps.toReal_ceil _
  isFinite_round := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_round _ := LawfulROps.toReal_round _
  toReal_sub_floor _ _ := by rw [LawfulROps.toReal_sub, LawfulROps.toReal_floor]
  floorInt_eq _ := LawfulROps.floorInt_eq _
  cellIndex_eq _ := LawfulROps.cellIndex_eq _ _
  cellIndex_of_isNaN h := by simp [LawfulROps.isNaN_eq_false] at h
  ofScientific_error_le _ := by
    simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero,
      LawfulROps.toReal_ofScientific]
  isFinite_pi := LawfulROps.isFinite _
  pi_error_le := by
    simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.pi_eq_ofReal, LawfulROps.toReal_ofReal]

end NumLean
