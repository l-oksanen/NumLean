module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import NumLean.Interfaces.Algebra.NormedAlgebra

@[expose] public section

namespace NumLean

/-- The principal complex square root `z ^ (1/2)` (`Complex.cpow`, branch cut along the negative
real axis, `re ≥ 0`). It is the value that `LawfulRCOps.csqrt_eq_ofComplex` prescribes; Mathlib has
no `Complex.sqrt`. -/
noncomputable def complexSqrt (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

@[hierarchy_graph algebra_ops]
class RCOps (R : outParam (Type u)) (K : Type v) extends NormedFieldOps R K,
    NormedAlgebraOps R K, Star K, BEq K where
  le : K → K → Prop
  lt : K → K → Prop
  decLe : DecidableRel le
  decLt : DecidableRel lt
  make : R → R → K
  re : K → R
  im : K → R
  I : K
  cexp : K → K
  csin : K → K
  ccos : K → K
  cpow : K → K → K
  /-- Machine precision of the real scalar of `K` (unit roundoff scale): generic code tests for
  zero by comparing with `machinePrec * scale`, never with `0`. It is `0` for exact models like `ℝ`. -/
  machinePrec : R
  -- logarithm, square root, remaining trigonometric and hyperbolic functions; on real scalars
  -- (`K = R`) these are the real functions (`clog = log`, `csqrt = sqrt`, `ctan = tan`, …)
  /-- Principal logarithm `log ‖z‖ + i arg z`, imaginary part in `(-π, π]` (`Complex.log`). -/
  clog : K → K
  /-- Principal square root, `re ≥ 0`, branch cut along the negative real axis
  (`NumLean.complexSqrt z = z ^ (1/2)`; Mathlib has no `Complex.sqrt`). -/
  csqrt : K → K
  /-- Tangent (`Complex.tan`). -/
  ctan : K → K
  /-- Hyperbolic sine (`Complex.sinh`). -/
  csinh : K → K
  /-- Hyperbolic cosine (`Complex.cosh`). -/
  ccosh : K → K
  /-- Hyperbolic tangent (`Complex.tanh`). -/
  ctanh : K → K
  -- modulus and argument, valued in the real scalar
  /-- Modulus `‖z‖` (`abs` on real scalars). -/
  cabs : K → R
  /-- Principal argument in `(-π, π]` (`Complex.arg`, `carg 0 = 0`); on real scalars
  `if x < 0 then π else 0`. -/
  carg : K → R

attribute [instance 200] RCOps.toNormedFieldOps RCOps.toNormedAlgebraOps RCOps.toStar RCOps.toBEq

@[hierarchy_graph algebra_lawful]
class LawfulDataRCOps {R : outParam (Type u)} (K : Type v) [RCOps R K]
    extends LawfulDataNormedFieldOps K where
  decEq : DecidableEq K
  reHom : K → ℝ
  imHom : K → ℝ

namespace RCOps

noncomputable def toComplex {R : outParam (Type u)} {K : Type v} [RCOps R K]
    [LawfulDataRCOps (R := R) K] (z : K) : ℂ where
  re := LawfulDataRCOps.reHom (R := R) z
  im := LawfulDataRCOps.imHom (R := R) z

noncomputable def ofComplex {R : outParam (Type u)} {K : Type v} [RCOps R K]
    [LawfulDataRCOps (R := R) K] (z : ℂ) : K :=
  RCOps.make (R := R) (K := K) (LawfulDataRNorm.requiv (E := K).symm z.re)
    (LawfulDataRNorm.requiv (E := K).symm z.im)

end RCOps

@[hierarchy_graph algebra_lawful]
class LawfulRCOps {R : outParam (Type u)} (K : Type v) [RCOps R K]
    [Zero R] [LawfulDataRCOps (R := R) K] : Prop extends LawfulNormedFieldOps K where
  le_refl : ∀ x : K, RCOps.le (R := R) x x
  le_trans : ∀ x y z : K, RCOps.le (R := R) x y → RCOps.le (R := R) y z →
    RCOps.le (R := R) x z
  lt_iff_le_not_ge : ∀ x y : K,
    RCOps.lt (R := R) x y ↔ RCOps.le (R := R) x y ∧ ¬ RCOps.le (R := R) y x
  le_antisymm : ∀ x y : K, RCOps.le (R := R) x y → RCOps.le (R := R) y x → x = y
  reHom_apply : ∀ z : K, LawfulDataRCOps.reHom (R := R) z =
    LawfulDataRNorm.requiv (E := K) (RCOps.re (R := R) z)
  imHom_apply : ∀ z : K, LawfulDataRCOps.imHom (R := R) z =
    LawfulDataRNorm.requiv (E := K) (RCOps.im (R := R) z)
  re_zero : LawfulDataRCOps.reHom (R := R) (0 : K) = 0
  re_add : ∀ z w : K, LawfulDataRCOps.reHom (R := R) (z + w) =
    LawfulDataRCOps.reHom (R := R) z + LawfulDataRCOps.reHom (R := R) w
  im_zero : LawfulDataRCOps.imHom (R := R) (0 : K) = 0
  im_add : ∀ z w : K, LawfulDataRCOps.imHom (R := R) (z + w) =
    LawfulDataRCOps.imHom (R := R) z + LawfulDataRCOps.imHom (R := R) w
  star_star : ∀ z : K, star (star z) = z
  star_mul : ∀ z w : K, star (z * w) = star w * star z
  star_add : ∀ z w : K, star (z + w) = star z + star w
  lt_rnorm_lt : ∀ x y : ℝ, 0 ≤ x → x < y → ∃ a : K,
    x < LawfulDataRNorm.requiv (E := K) (RNorm.rnorm a) ∧
      LawfulDataRNorm.requiv (E := K) (RNorm.rnorm a) < y
  /-- Completeness for the metric `requiv (rnorm (x - y))`, stated on sequences. -/
  complete : ∀ u : ℕ → K,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (u m - u n)) < ε) →
    ∃ a : K, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (u n - a)) < ε
  I_re : LawfulDataRCOps.reHom (R := R) (RCOps.I (R := R) (K := K)) = 0
  I_mul_I : RCOps.I (R := R) (K := K) = 0 ∨
    RCOps.I (R := R) (K := K) * RCOps.I (R := R) (K := K) = -1
  re_add_im : ∀ z : K,
    RCOps.make (R := R) (K := K) (RCOps.re (R := R) z) (RCOps.im (R := R) z) = z
  re_add_im_algebraMap : ∀ z : K,
    NormedAlgebraOps.algebraMap (R := R) (A := K) (RCOps.re (R := R) z) +
      NormedAlgebraOps.algebraMap (R := R) (A := K) (RCOps.im (R := R) z) *
        RCOps.I (R := R) (K := K) = z
  ofReal_re : ∀ r : R, LawfulDataRCOps.reHom (R := R)
    (RCOps.make (R := R) (K := K) r 0) = LawfulDataRNorm.requiv (E := K) r
  ofReal_im : ∀ r : R, LawfulDataRCOps.imHom (R := R)
    (RCOps.make (R := R) (K := K) r 0) = 0
  ofReal_re_algebraMap : ∀ r : R, LawfulDataRCOps.reHom (R := R)
    (NormedAlgebraOps.algebraMap (R := R) (A := K) r) = LawfulDataRNorm.requiv (E := K) r
  ofReal_im_algebraMap : ∀ r : R, LawfulDataRCOps.imHom (R := R)
    (NormedAlgebraOps.algebraMap (R := R) (A := K) r) = 0
  mul_re : ∀ z w : K, LawfulDataRCOps.reHom (R := R) (z * w) =
    LawfulDataRCOps.reHom (R := R) z * LawfulDataRCOps.reHom (R := R) w -
      LawfulDataRCOps.imHom (R := R) z * LawfulDataRCOps.imHom (R := R) w
  mul_im : ∀ z w : K, LawfulDataRCOps.imHom (R := R) (z * w) =
    LawfulDataRCOps.reHom (R := R) z * LawfulDataRCOps.imHom (R := R) w +
      LawfulDataRCOps.imHom (R := R) z * LawfulDataRCOps.reHom (R := R) w
  conj_re : ∀ z : K, LawfulDataRCOps.reHom (R := R) (star z) =
    LawfulDataRCOps.reHom (R := R) z
  conj_im : ∀ z : K, LawfulDataRCOps.imHom (R := R) (star z) =
    -LawfulDataRCOps.imHom (R := R) z
  conj_I : star (RCOps.I (R := R) (K := K)) = -RCOps.I (R := R) (K := K)
  rnorm_sq_eq_def : ∀ z : K, LawfulDataRNorm.requiv (E := K) (RNorm.rnorm z) ^ 2 =
    LawfulDataRCOps.reHom (R := R) z * LawfulDataRCOps.reHom (R := R) z +
      LawfulDataRCOps.imHom (R := R) z * LawfulDataRCOps.imHom (R := R) z
  mul_im_I : ∀ z : K,
    LawfulDataRCOps.imHom (R := R) z *
        LawfulDataRCOps.imHom (R := R) (RCOps.I (R := R) (K := K)) =
      LawfulDataRCOps.imHom (R := R) z
  le_iff_re_im : ∀ {z w : K}, RCOps.le (R := R) z w ↔
    LawfulDataRCOps.reHom (R := R) z ≤ LawfulDataRCOps.reHom (R := R) w ∧
      LawfulDataRCOps.imHom (R := R) z = LawfulDataRCOps.imHom (R := R) w
  cexp_eq_ofComplex : ∀ z : K, RCOps.cexp z =
    RCOps.ofComplex (R := R) (K := K) (Complex.exp (RCOps.toComplex (R := R) z))
  csin_eq_ofComplex : ∀ z : K, RCOps.csin z =
    RCOps.ofComplex (R := R) (K := K) (Complex.sin (RCOps.toComplex (R := R) z))
  ccos_eq_ofComplex : ∀ z : K, RCOps.ccos z =
    RCOps.ofComplex (R := R) (K := K) (Complex.cos (RCOps.toComplex (R := R) z))
  cpow_eq_ofComplex : ∀ z w : K, RCOps.cpow z w =
    RCOps.ofComplex (R := R) (K := K)
      (Complex.cpow (RCOps.toComplex (R := R) z) (RCOps.toComplex (R := R) w))
  machinePrec_nonneg : 0 ≤ LawfulDataRNorm.requiv (E := K) (RCOps.machinePrec (R := R) (K := K))
  clog_eq_ofComplex : ∀ z : K, RCOps.clog z =
    RCOps.ofComplex (R := R) (K := K) (Complex.log (RCOps.toComplex (R := R) z))
  csqrt_eq_ofComplex : ∀ z : K, RCOps.csqrt z =
    RCOps.ofComplex (R := R) (K := K) (complexSqrt (RCOps.toComplex (R := R) z))
  ctan_eq_ofComplex : ∀ z : K, RCOps.ctan z =
    RCOps.ofComplex (R := R) (K := K) (Complex.tan (RCOps.toComplex (R := R) z))
  csinh_eq_ofComplex : ∀ z : K, RCOps.csinh z =
    RCOps.ofComplex (R := R) (K := K) (Complex.sinh (RCOps.toComplex (R := R) z))
  ccosh_eq_ofComplex : ∀ z : K, RCOps.ccosh z =
    RCOps.ofComplex (R := R) (K := K) (Complex.cosh (RCOps.toComplex (R := R) z))
  ctanh_eq_ofComplex : ∀ z : K, RCOps.ctanh z =
    RCOps.ofComplex (R := R) (K := K) (Complex.tanh (RCOps.toComplex (R := R) z))
  cabs_eq : ∀ z : K,
    LawfulDataRNorm.requiv (E := K) (RCOps.cabs z) = ‖RCOps.toComplex (R := R) z‖
  carg_eq : ∀ z : K,
    LawfulDataRNorm.requiv (E := K) (RCOps.carg z) = Complex.arg (RCOps.toComplex (R := R) z)

@[hierarchy_graph algebra_lawful]
class LawfulRCLikeOps (K : Type v) [RCOps ℝ K]
    [LawfulDataRCOps (R := ℝ) K] extends LawfulRCOps K where
  re_apply : ∀ z : K, RCOps.re (R := ℝ) z = LawfulDataRCOps.reHom (R := ℝ) z
  im_apply : ∀ z : K, RCOps.im (R := ℝ) z = LawfulDataRCOps.imHom (R := ℝ) z
  re_add_im_algebraMap_real : ∀ z : K,
    NormedAlgebraOps.algebraMap (R := ℝ) (A := K) (LawfulDataRCOps.reHom (R := ℝ) z) +
      NormedAlgebraOps.algebraMap (R := ℝ) (A := K) (LawfulDataRCOps.imHom (R := ℝ) z) *
        RCOps.I (R := ℝ) (K := K) = z
  ofReal_re_algebraMap_real : ∀ r : ℝ,
    LawfulDataRCOps.reHom (R := ℝ) (NormedAlgebraOps.algebraMap (R := ℝ) (A := K) r) = r
  ofReal_im_algebraMap_real : ∀ r : ℝ,
    LawfulDataRCOps.imHom (R := ℝ) (NormedAlgebraOps.algebraMap (R := ℝ) (A := K) r) = 0

/-- The angle of the point `(x, y)` in `(-π, π]` by case analysis (`atan2 y x`, `y` first), with
`realAtan2 0 0 = 0`. It is the value that `LawfulROps.atan2_eq_ofReal` prescribes; there are no
signed zeros in `ℝ`, so the `atan2 (±0) (-0)` corner cases of C do not exist at the model level. -/
noncomputable def realAtan2 (y x : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y / x)
  else if x < 0 then (if 0 ≤ y then Real.arctan (y / x) + Real.pi else Real.arctan (y / x) - Real.pi)
  else if 0 < y then Real.pi / 2
  else if y < 0 then -(Real.pi / 2)
  else 0

/-- The real cube root, odd and total: `realCbrt x = sign x * |x| ^ (1/3)` (`Real.rpow` alone is
not the cube root for negative arguments). It is the value that `LawfulROps.cbrt_eq_ofReal`
prescribes; Mathlib has no `Real.cbrt`. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  if x < 0 then -((-x) ^ (1 / 3 : ℝ)) else x ^ (1 / 3 : ℝ)

@[hierarchy_graph algebra_ops]
class ROps (R : Type u) extends RCOps R R where
  -- decLL : DecidableLT R
  -- decLE : DecidableLE R
  exp : R → R
  sin : R → R
  cos : R → R
  pow : R → R → R
  log : R → R
  sqrt : R → R
  floor : R → Int
  ceil : R → Int
  round : R → Int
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

attribute [instance 200] ROps.toRCOps

@[hierarchy_graph algebra_lawful]
class LawfulDataROps (R : Type u) [ROps R] extends LawfulDataRCOps (R := R) R

namespace ROps

instance instLE {R : Type u} [ROps R] : LE R where
  le := RCOps.le (R := R) (K := R)

instance instLT {R : Type u} [ROps R] : LT R where
  lt := RCOps.lt (R := R) (K := R)

/- `macro_inline`: the compiler never inlines instances in its base phase, where specialization
runs, so a plain (or `@[inline]`) instance stays an opaque call and `x ≤ y` at `R = Float` boxes
both operands and applies the `decLe` closure. Expanding to the field projection when the code is
converted to LCNF lets specialization reduce it to `Float.decLe`. -/
@[macro_inline]
instance instDecidableLE {R : Type u} [ROps R] : DecidableRel (· ≤ · : R → R → Prop) :=
  RCOps.decLe (R := R) (K := R)

@[macro_inline]
instance instDecidableLT {R : Type u} [ROps R] : DecidableRel (· < · : R → R → Prop) :=
  RCOps.decLt (R := R) (K := R)

noncomputable def toReal {R : Type u} [ROps R] [LawfulDataROps R] (x : R) : ℝ :=
  LawfulDataRNorm.requiv (E := R) x

noncomputable def ofReal {R : Type u} [ROps R] [LawfulDataROps R] (x : ℝ) : R :=
  LawfulDataRNorm.requiv (E := R).symm x

end ROps

@[hierarchy_graph algebra_lawful]
class LawfulROps (R : Type u) [ROps R] [LawfulDataROps R] : Prop extends
    LawfulRCOps (R := R) R where
  algebraMap_eq_self : ∀ x : R, NormedAlgebraOps.algebraMap (R := R) (A := R) x = x
  rnorm_ofReal : ∀ x : ℝ,
    LawfulDataRNorm.requiv (E := R) (RNorm.rnorm (ROps.ofReal (R := R) x)) = ‖x‖
  requiv_zero : LawfulDataRNorm.requiv (E := R) (0 : R) = 0
  requiv_one : LawfulDataRNorm.requiv (E := R) (1 : R) = 1
  requiv_add : ∀ x y : R, LawfulDataRNorm.requiv (E := R) (x + y) =
    LawfulDataRNorm.requiv (E := R) x + LawfulDataRNorm.requiv (E := R) y
  requiv_mul : ∀ x y : R, LawfulDataRNorm.requiv (E := R) (x * y) =
    LawfulDataRNorm.requiv (E := R) x * LawfulDataRNorm.requiv (E := R) y
  requiv_le : ∀ x y : R, x ≤ y ↔
    LawfulDataRNorm.requiv (E := R) x ≤ LawfulDataRNorm.requiv (E := R) y
  re_eq : ∀ x : R, LawfulDataRCOps.reHom (R := R) x = ROps.toReal x
  im_eq_zero : ∀ x : R, LawfulDataRCOps.imHom (R := R) x = 0
  I_eq_zero : RCOps.I (R := R) (K := R) = 0
  make_eq_re : ∀ x y : R, RCOps.make (R := R) (K := R) x y = x
  lt_iff_toReal_lt : ∀ {x y : R}, x < y ↔ ROps.toReal x < ROps.toReal y
  exp_eq_ofReal : ∀ x : R, ROps.exp x = ROps.ofReal (Real.exp (ROps.toReal x))
  sin_eq_ofReal : ∀ x : R, ROps.sin x = ROps.ofReal (Real.sin (ROps.toReal x))
  cos_eq_ofReal : ∀ x : R, ROps.cos x = ROps.ofReal (Real.cos (ROps.toReal x))
  pow_eq_ofReal : ∀ x y : R, ROps.pow x y = ROps.ofReal (ROps.toReal x ^ ROps.toReal y)
  log_eq_ofReal : ∀ x : R, ROps.log x = ROps.ofReal (Real.log (ROps.toReal x))
  sqrt_eq_ofReal : ∀ x : R, ROps.sqrt x = ROps.ofReal (Real.sqrt (ROps.toReal x))
  floor_eq_toReal : ∀ x : R, ROps.floor x = Int.floor (ROps.toReal x)
  ceil_eq_toReal : ∀ x : R, ROps.ceil x = Int.ceil (ROps.toReal x)
  round_eq_toReal : ∀ x : R, ROps.round x = round (ROps.toReal x)
  acos_eq_ofReal : ∀ x : R, ROps.acos x = ROps.ofReal (Real.arccos (ROps.toReal x))
  asin_eq_ofReal : ∀ x : R, ROps.asin x = ROps.ofReal (Real.arcsin (ROps.toReal x))
  atan_eq_ofReal : ∀ x : R, ROps.atan x = ROps.ofReal (Real.arctan (ROps.toReal x))
  /-- Total law: `atan2 y x` is the angle of `(x, y)` in `(-π, π]` (`realAtan2`, including the
  quadrant cases and `atan2 0 0 = 0`). -/
  atan2_eq_ofReal : ∀ y x : R,
    ROps.atan2 y x = ROps.ofReal (realAtan2 (ROps.toReal y) (ROps.toReal x))
  pi_eq_ofReal : ROps.pi (R := R) = ROps.ofReal Real.pi
  tan_eq_ofReal : ∀ x : R, ROps.tan x = ROps.ofReal (Real.tan (ROps.toReal x))
  sinh_eq_ofReal : ∀ x : R, ROps.sinh x = ROps.ofReal (Real.sinh (ROps.toReal x))
  cosh_eq_ofReal : ∀ x : R, ROps.cosh x = ROps.ofReal (Real.cosh (ROps.toReal x))
  tanh_eq_ofReal : ∀ x : R, ROps.tanh x = ROps.ofReal (Real.tanh (ROps.toReal x))
  asinh_eq_ofReal : ∀ x : R, ROps.asinh x = ROps.ofReal (Real.arsinh (ROps.toReal x))
  acosh_eq_ofReal : ∀ x : R, ROps.acosh x = ROps.ofReal (Real.arcosh (ROps.toReal x))
  atanh_eq_ofReal : ∀ x : R, ROps.atanh x = ROps.ofReal (Real.artanh (ROps.toReal x))
  exp2_eq_ofReal : ∀ x : R, ROps.exp2 x = ROps.ofReal ((2 : ℝ) ^ ROps.toReal x)
  log2_eq_ofReal : ∀ x : R, ROps.log2 x = ROps.ofReal (Real.logb 2 (ROps.toReal x))
  log10_eq_ofReal : ∀ x : R, ROps.log10 x = ROps.ofReal (Real.logb 10 (ROps.toReal x))
  /-- Total law through `realCbrt` (odd cube root). -/
  cbrt_eq_ofReal : ∀ x : R, ROps.cbrt x = ROps.ofReal (realCbrt (ROps.toReal x))
  toReal_abs : ∀ x : R, ROps.toReal (ROps.abs x) = |ROps.toReal x|
  toReal_max : ∀ x y : R,
    ROps.toReal (ROps.max x y) = Max.max (ROps.toReal x) (ROps.toReal y)
  toReal_min : ∀ x y : R,
    ROps.toReal (ROps.min x y) = Min.min (ROps.toReal x) (ROps.toReal y)
  isNaN_eq_false : ∀ x : R, ROps.isNaN x = false
  isFinite_eq_true : ∀ x : R, ROps.isFinite x = true
  isInf_eq_false : ∀ x : R, ROps.isInf x = false

/-- A scalar `K` over the real scalar `R` reads the values in `R` (its norm, `re`, `im`) through
`R`'s own identification with `ℝ`. Needed whenever `R`'s operations (e.g. `ROps.sqrt`) act on
values produced by `K` (e.g. `RCOps.re`), as in the norm `sqrt (re ⟪x, x⟫)` of a tensor over `K`.
Holds by `rfl` for `K := R` and for a Mathlib `RCLike K` over `ℝ`. -/
@[hierarchy_graph algebra_lawful]
class LawfulRCOpsOver (R : Type u) (K : Type v) [RCOps R K] [ROps R] [LawfulDataROps R]
    [LawfulDataRCOps (R := R) K] : Prop where
  requiv_eq : ∀ r : R,
    LawfulDataRNorm.requiv (E := K) r = LawfulDataRNorm.requiv (E := R) r

instance instLawfulRCOpsOverSelf {R : Type u} [ROps R] [LawfulDataROps R] :
    LawfulRCOpsOver R R where
  requiv_eq _ := rfl

/-- A normed `E` with norm values in the real scalar `R` reads those values through `R`'s own
identification with `ℝ`. Needed whenever `R`'s operations (e.g. `ROps.sqrt`) act on norms produced
by `E`, as in the L2 norm of a product. Holds by `rfl` for `E := R` and for a Mathlib normed group
over `ℝ`; `instLawfulRNormOverOfLawfulRCOpsOver` covers the scalars. -/
@[hierarchy_graph algebra_lawful]
class LawfulRNormOver (R : Type u) (E : Type v) [RNorm E R] [ROps R] [LawfulDataROps R]
    [LawfulDataRNorm E] : Prop where
  requiv_eq : ∀ r : R,
    LawfulDataRNorm.requiv (E := E) r = LawfulDataRNorm.requiv (E := R) r

instance instLawfulRNormOverOfLawfulRCOpsOver {R : Type u} {K : Type v} [RCOps R K] [ROps R]
    [LawfulDataROps R] [LawfulDataRCOps (R := R) K] [LawfulRCOpsOver R K] :
    LawfulRNormOver R K where
  requiv_eq := LawfulRCOpsOver.requiv_eq

namespace LawfulROps

lemma floor_toReal_le {R : Type u} [ROps R] [LawfulDataROps R] [LawfulROps R] (x : R) :
    ((ROps.floor x : Int) : ℝ) ≤ ROps.toReal x := by
  rw [LawfulROps.floor_eq_toReal]
  exact Int.floor_le _

lemma toReal_lt_floor_add_one {R : Type u} [ROps R] [LawfulDataROps R] [LawfulROps R] (x : R) :
    ROps.toReal x < (ROps.floor x : ℝ) + 1 := by
  rw [LawfulROps.floor_eq_toReal]
  exact Int.lt_floor_add_one _

end LawfulROps

namespace realAtan2

theorem of_pos {y x : ℝ} (hx : 0 < x) : realAtan2 y x = Real.arctan (y / x) := by
  simp [realAtan2, hx]

theorem of_neg_of_nonneg {y x : ℝ} (hx : x < 0) (hy : 0 ≤ y) :
    realAtan2 y x = Real.arctan (y / x) + Real.pi := by
  simp [realAtan2, hx, hx.not_gt, hy]

theorem of_neg_of_neg {y x : ℝ} (hx : x < 0) (hy : y < 0) :
    realAtan2 y x = Real.arctan (y / x) - Real.pi := by
  simp [realAtan2, hx, hx.not_gt, hy.not_ge]

end realAtan2

namespace complexSqrt

theorem zero : complexSqrt 0 = 0 := by
  simp [complexSqrt]

theorem mul_self (z : ℂ) : complexSqrt z * complexSqrt z = z := by
  by_cases hz : z = 0
  · simp [hz, zero]
  · rw [complexSqrt, ← Complex.cpow_add _ _ hz]
    norm_num

theorem ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : complexSqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [complexSqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

end complexSqrt

namespace realCbrt

theorem of_nonneg {x : ℝ} (hx : 0 ≤ x) : realCbrt x = x ^ (1 / 3 : ℝ) := by
  simp [realCbrt, hx.not_gt]

theorem of_neg {x : ℝ} (hx : x < 0) : realCbrt x = -((-x) ^ (1 / 3 : ℝ)) := by
  simp [realCbrt, hx]

theorem pow_three (x : ℝ) : realCbrt x ^ 3 = x := by
  have h : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 3 : ℝ)) ^ 3 = y := fun y hy => by
    rw [← Real.rpow_mul_natCast hy]
    norm_num
  by_cases hx : x < 0
  · rw [of_neg hx, neg_pow, h _ (by linarith)]
    ring
  · exact (of_nonneg (not_lt.mp hx)).symm ▸ h x (not_lt.mp hx)

theorem pow_three_cbrt (x : ℝ) : realCbrt (x ^ 3) = x := by
  have h : ∀ y : ℝ, 0 ≤ y → (y ^ 3) ^ (1 / 3 : ℝ) = y := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  by_cases hx : x < 0
  · have : x ^ 3 < 0 := Odd.pow_neg (by decide) hx
    rw [of_neg this, ← Odd.neg_pow (by decide), h (-x) (by linarith), neg_neg]
  · have hx' := not_lt.mp hx
    rw [of_nonneg (pow_nonneg hx' 3), h x hx']

end realCbrt

end NumLean
