/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import NumLean.Scalar.RCOps

/-!
# Operations of a real scalar

Tier 1. `ROps R` is the data of a real scalar `R`: the field operations and `RCOps R R`, and the
real functions (`exp`, `log`, `sqrt`, `fma`, `floor`, `max`, …) with the classification `isNaN`,
`isFinite`, `isInf` and the machine precision. `ROps.IsFinite` is the `Prop` form of `isFinite`,
with its `Decidable` instance, and the order of `R` is the order of `RCOps`. `LawfulROps` is the
exact model: `toReal` is a bijective field and order homomorphism onto `ℝ` and every operation is
the real function read through it.

The lemmas on `ROps` and `LawfulROps` are in `NumLean/Scalar/ROpsLemmas.lean`, the Mathlib bridge
of `ℝ` in `NumLean/Scalar/Bridge/RCLike.lean`. The complex operations are in
`NumLean/Scalar/RCOps.lean`.
-/

@[expose] public section

namespace NumLean

@[hierarchy_graph algebra_ops]
class ROps (R : Type u) extends FieldOps R, RCOps R R where
  exp : R → R
  sin : R → R
  cos : R → R
  pow : R → R → R
  log : R → R
  sqrt : R → R
  /-- Fused multiply-add, `fma x y z`: `x * y + z` rounded once on floats (core's `Float.fma`, C's
  `fma`/`fmaf`), the exact `x * y + z` on exact models. -/
  fma : R → R → R → R
  /-- Round down to an integer, as `floor`/`numpy.floor`: exact on finite values (and keeps the sign
  of a zero result on floats: `floor (-0) = -0`); NaN and `±∞` pass through. -/
  floor : R → R
  /-- Round up to an integer, as `ceil`/`numpy.ceil`: exact on finite values (`ceil (-0.3) = -0` on
  floats); NaN and `±∞` pass through. -/
  ceil : R → R
  /-- Round to the nearest integer, halves away from zero, as `round`/`numpy.round` of C (not
  Mathlib's `round`, which rounds halves up; see `realRound`): exact on finite values; NaN and `±∞`
  pass through. -/
  round : R → R
  /-- The exact integer `⌊x⌋`, with no saturation: `0` for NaN and `±∞`. Code off the hot path
  (see `cellIndex` for the clamped index). -/
  floorInt : R → Int
  /-- The cell index `⌊x⌋` clamped to `[0, n]`, for interpolation: NaN and `-∞` give `0`, `+∞`
  gives `n`. -/
  cellIndex : R → (n : Nat) → Fin (n + 1)
  /-- The smallest positive subnormal number (NumPy's `finfo.smallest_subnormal`); `0` on exact
  models, which have no subnormals. -/
  minSubnormal : R
  /-- Inverse cosine, values in `[0, π]` (`Real.arccos`; `acosf`/`acos` for floats). -/
  acos : R → R
  /-- Inverse sine, values in `[-π/2, π/2]` (`Real.arcsin`; `asinf`/`asin` for floats). -/
  asin : R → R
  /-- Inverse tangent, values in `(-π/2, π/2)` (`Real.arctan`). -/
  atan : R → R
  /-- Two-argument arctangent, **`atan2 y x` with `y` first**, as C's `atan2(y, x)`: the angle of
  the point `(x, y)` in `(-π, π]`. Its law is stated through `NumLean.realAtan2`. -/
  atan2 : R → R → R
  /-- The constant `π` (the correctly rounded value for floating point types). -/
  pi : R
  -- trigonometric and hyperbolic functions
  /-- Tangent (`Real.tan`; `tan`/`tanf` for floats). -/
  tan : R → R
  /-- Hyperbolic sine (`Real.sinh`). -/
  sinh : R → R
  /-- Hyperbolic cosine (`Real.cosh`). -/
  cosh : R → R
  /-- Hyperbolic tangent (`Real.tanh`). -/
  tanh : R → R
  /-- Inverse hyperbolic sine (`Real.arsinh`). -/
  asinh : R → R
  /-- Inverse hyperbolic cosine, values in `[0, ∞)` on the domain `[1, ∞)` (`Real.arcosh`;
  floats give NaN below `1`, `Real.arcosh` some junk value). -/
  acosh : R → R
  /-- Inverse hyperbolic tangent on `(-1, 1)` (`Real.artanh`, which is `0` outside `(-1, 1)`;
  floats give `±∞` at `±1` and NaN beyond). -/
  atanh : R → R
  -- exponentials, logarithms and roots in other bases
  /-- `2 ^ x` (`Real.rpow`; `exp2`/`exp2f` for floats). -/
  exp2 : R → R
  /-- Base-2 logarithm (`Real.logb 2`). -/
  log2 : R → R
  /-- Base-10 logarithm (`Real.logb 10`). -/
  log10 : R → R
  /-- Real cube root, defined for negative arguments too (`NumLean.realCbrt`). -/
  cbrt : R → R
  -- absolute value, max, min
  /-- Absolute value (`|·|`; `fabs` for floats). -/
  abs : R → R
  /-- Maximum. On floats NaN propagates: `max x y` is NaN if `x` or `y` is (IEEE 754-2019
  `maximum`, not C's `fmax`); signed zeros are not ordered (`max (-0) 0` is either zero). -/
  max : R → R → R
  /-- Minimum, NaN-propagating on floats like `max`. -/
  min : R → R → R
  -- floating point classification; constant (`false`, `true`, `false`) on exact models like `ℝ`
  /-- Is `x` a NaN? Lets generic code detect divergence without the `x != x` trick. -/
  isNaN : R → Bool
  /-- Is `x` neither infinite nor NaN? -/
  isFinite : R → Bool
  /-- Is `x` `+∞` or `-∞`? -/
  isInf : R → Bool
  /-- Machine precision of the real scalar (unit roundoff scale; `Float64`: `2⁻⁵²`, `Float32`: `2⁻²³`).
  Generic code decides whether a quantity is zero by comparing with `machinePrec * scale`, where `scale`
  is the natural magnitude of the quantity (for example the norm of the inputs it was computed from):
  never `x == 0`, and never a bare `|x| ≤ machinePrec`, which is wrong whenever the data are not of
  size one. It is `0` for exact models like `ℝ`, so there the specifications stay exact. A complex
  scalar `K` over `R` has no field of its own: use `ROps.machinePrec (R := R)`, so the two cannot
  drift. The laws are `LawfulROps.toReal_machinePrec` (`0` at exact models) and
  `LawfulRoundingROps.unitRoundoff_nonneg` (rounding models). -/
  machinePrec : R
  -- laws of the data (stated literally; the defaults are `rfl`): a real scalar
  -- is its own complex scalar with zero imaginary part, and the complex functions are the real ones
  im_eq_zero : ∀ x : R, RCOps.im x = 0 := by intros; rfl
  make_eq : ∀ x y : R, RCOps.make x y = x := by intros; rfl
  I_eq_zero : RCOps.I (K := R) = 0 := by intros; rfl

attribute [instance 200] ROps.toFieldOps ROps.toRCOps

namespace ROps

variable {R : Type u} [ROps R]

/-- `x` is finite: neither infinite nor NaN (`ROps.isFinite x = true`); every value of an exact
model is. The `Prop` form of the `Bool` test, in which the rounding laws are stated. -/
def IsFinite (x : R) : Prop := ROps.isFinite x = true

/-- `macro_inline` for the same reason as `instDecidableLE` below: `if IsFinite x then …` must
specialize to the `isFinite` test (C `isfinite`) instead of an opaque instance call. -/
@[macro_inline]
instance (x : R) : Decidable (IsFinite x) :=
  instDecidableEqBool (ROps.isFinite x) true

instance instLE : LE R where
  le := RCOps.le (R := R) (K := R)

instance instLT : LT R where
  lt := RCOps.lt (R := R) (K := R)

/-- Decidability of `≤` through `RCOps.decLe`.

`macro_inline`: the compiler never inlines instances in its base phase, where specialization
runs, so a plain (or `@[inline]`) instance stays an opaque call and `x ≤ y` at `R = Float64` boxes
both operands and applies the `decLe` closure. Expanding to the field projection when the code is
converted to LCNF lets specialization reduce it to `Float.decLe`. -/
@[macro_inline]
instance instDecidableLE : DecidableRel (· ≤ · : R → R → Prop) :=
  RCOps.decLe (R := R) (K := R)

/-- Decidability of `<` through `RCOps.decLt`; `macro_inline` for the reason given at
`instDecidableLE`. -/
@[macro_inline]
instance instDecidableLT : DecidableRel (· < · : R → R → Prop) :=
  RCOps.decLt (R := R) (K := R)

end ROps

/-- A complex scalar is finite when both parts are. -/
def RCOps.IsFinite {R : Type u} {K : Type v} [ROps R] [RCOps R K] (z : K) : Prop :=
  ROps.IsFinite (RCOps.re z) ∧ ROps.IsFinite (RCOps.im z)

@[macro_inline]
instance {R : Type u} {K : Type v} [ROps R] [RCOps R K] (z : K) : Decidable (RCOps.IsFinite z) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The exact model of a real scalar: `toReal` is a bijective field and order homomorphism onto
`ℝ`, and every operation is the real function read through it (`ToReal.ofReal` is its inverse). -/
@[hierarchy_graph algebra_lawful]
class LawfulROps (R : Type u) [ROps R] [ToReal R] : Prop extends
    LawfulRCOps (R := R) R where
  toReal_bijective : Function.Bijective (toReal : R → ℝ)
  rnorm_ofReal : ∀ x : ℝ, toReal (RNorm.rnorm (ToReal.ofReal x : R)) = ‖x‖
  toReal_mul : ∀ x y : R, toReal (x * y) = toReal x * toReal y
  /-- The exact model has no rounding: `unitRoundoff R = 0` (`toReal_zero` and `toReal_add` come from
  `LawfulRCOps`; `toReal_one`, `toReal_sub`, `toReal_div` and the order laws are derived). -/
  toReal_machinePrec : toReal (ROps.machinePrec (R := R)) = 0
  algebraMap_eq : ∀ x : R, AlgebraOps.algebraMap (R := R) (A := R) x = x
  smul_eq_mul : ∀ x y : R, (AlgebraOps.toSMul (R := R) (A := R)).smul x y = x * y
  star_eq : ∀ x : R, star x = x
  exp_eq_ofReal : ∀ x : R, ROps.exp x = ToReal.ofReal (Real.exp (toReal x))
  sin_eq_ofReal : ∀ x : R, ROps.sin x = ToReal.ofReal (Real.sin (toReal x))
  cos_eq_ofReal : ∀ x : R, ROps.cos x = ToReal.ofReal (Real.cos (toReal x))
  pow_eq_ofReal : ∀ x y : R, ROps.pow x y = ToReal.ofReal (toReal x ^ toReal y)
  log_eq_ofReal : ∀ x : R, ROps.log x = ToReal.ofReal (Real.log (toReal x))
  sqrt_eq_ofReal : ∀ x : R, ROps.sqrt x = ToReal.ofReal (Real.sqrt (toReal x))
  toReal_fma : ∀ x y z : R, toReal (ROps.fma x y z) = toReal x * toReal y + toReal z
  toReal_floor : ∀ x : R, toReal (ROps.floor x) = (⌊toReal x⌋ : ℝ)
  toReal_ceil : ∀ x : R, toReal (ROps.ceil x) = (⌈toReal x⌉ : ℝ)
  /-- Halves round away from zero (`realRound`, not Mathlib's `round`). -/
  toReal_round : ∀ x : R, toReal (ROps.round x) = (realRound (toReal x) : ℝ)
  floorInt_eq : ∀ x : R, ROps.floorInt x = ⌊toReal x⌋
  cellIndex_eq : ∀ (x : R) (n : ℕ),
    (((ROps.cellIndex x n : Fin (n + 1)) : ℕ) : ℤ) = max 0 (min ⌊toReal x⌋ (n : ℤ))
  toReal_minSubnormal : toReal (ROps.minSubnormal (R := R)) = 0
  acos_eq_ofReal : ∀ x : R, ROps.acos x = ToReal.ofReal (Real.arccos (toReal x))
  asin_eq_ofReal : ∀ x : R, ROps.asin x = ToReal.ofReal (Real.arcsin (toReal x))
  atan_eq_ofReal : ∀ x : R, ROps.atan x = ToReal.ofReal (Real.arctan (toReal x))
  /-- Total law: `atan2 y x` is the angle of `(x, y)` in `(-π, π]` (`realAtan2`, including the
  quadrant cases and `atan2 0 0 = 0`). -/
  atan2_eq_ofReal : ∀ y x : R,
    ROps.atan2 y x = ToReal.ofReal (realAtan2 (toReal y) (toReal x))
  pi_eq_ofReal : ROps.pi (R := R) = ToReal.ofReal Real.pi
  tan_eq_ofReal : ∀ x : R, ROps.tan x = ToReal.ofReal (Real.tan (toReal x))
  sinh_eq_ofReal : ∀ x : R, ROps.sinh x = ToReal.ofReal (Real.sinh (toReal x))
  cosh_eq_ofReal : ∀ x : R, ROps.cosh x = ToReal.ofReal (Real.cosh (toReal x))
  tanh_eq_ofReal : ∀ x : R, ROps.tanh x = ToReal.ofReal (Real.tanh (toReal x))
  asinh_eq_ofReal : ∀ x : R, ROps.asinh x = ToReal.ofReal (Real.arsinh (toReal x))
  acosh_eq_ofReal : ∀ x : R, ROps.acosh x = ToReal.ofReal (Real.arcosh (toReal x))
  atanh_eq_ofReal : ∀ x : R, ROps.atanh x = ToReal.ofReal (Real.artanh (toReal x))
  exp2_eq_ofReal : ∀ x : R, ROps.exp2 x = ToReal.ofReal ((2 : ℝ) ^ toReal x)
  log2_eq_ofReal : ∀ x : R, ROps.log2 x = ToReal.ofReal (Real.logb 2 (toReal x))
  log10_eq_ofReal : ∀ x : R, ROps.log10 x = ToReal.ofReal (Real.logb 10 (toReal x))
  /-- Total law through `realCbrt` (odd cube root). -/
  cbrt_eq_ofReal : ∀ x : R, ROps.cbrt x = ToReal.ofReal (realCbrt (toReal x))
  toReal_abs : ∀ x : R, toReal (ROps.abs x) = |toReal x|
  toReal_max : ∀ x y : R,
    toReal (ROps.max x y) = Max.max (toReal x) (toReal y)
  toReal_min : ∀ x y : R,
    toReal (ROps.min x y) = Min.min (toReal x) (toReal y)
  isNaN_eq_false : ∀ x : R, ROps.isNaN x = false
  /-- Every value of the exact model is finite. -/
  isFinite : ∀ x : R, ROps.IsFinite x
  isInf_eq_false : ∀ x : R, ROps.isInf x = false
end NumLean
