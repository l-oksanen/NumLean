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
public import NumLean.Mathlib.Analysis.SpecialFunctions.Reference

@[expose] public section

namespace NumLean

/-- The operations of a real or complex scalar `K` over its real scalar `R`, whose arithmetic
`[FieldOps R]` is a parameter (for `ROps R`, `K = R`, it is the `FieldOps R` parent).

Besides the data, the class states the laws that hold for every instance, floats and complex floats
included, literally (no `toReal`, no order, no exactness), with default proofs `by intros; rfl`. The
laws of the imaginary part that real scalars break are in `ComplexPairOps`; the ones floats break
are in `LawfulRCOps` and `LawfulRoundingRCOps`. -/
@[hierarchy_graph algebra_ops]
class RCOps (R : outParam (Type u)) (K : Type v) [FieldOps R] extends FieldOps K, RNorm K R,
    AlgebraOps R K, Star K, BEq K where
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
  -- laws that hold for every instance (stated literally; the defaults are `rfl`)
  rnorm_eq_cabs : ∀ z : K, RNorm.rnorm z = cabs z := by intros; rfl
  /-- The real action is componentwise. (Not `algebraMap r * z`: that differs for complex floats
  with `±∞`, NaN or signed zeros.) -/
  smul_eq_make : ∀ (r : R) (z : K), r • z = make (r * re z) (r * im z) := by intros; rfl
  re_make : ∀ a b : R, re (make a b) = a := by intros; rfl
  make_re_im : ∀ z : K, make (re z) (im z) = z := by intros; rfl
  algebraMap_eq_make : ∀ r : R, algebraMap r = make r 0 := by intros; rfl
  star_eq_make : ∀ z : K, star z = make (re z) (-im z) := by intros; rfl
  re_zero : re (0 : K) = 0 := by intros; rfl
  re_add : ∀ z w : K, re (z + w) = re z + re w := by intros; rfl
  re_sub : ∀ z w : K, re (z - w) = re z - re w := by intros; rfl
  re_neg : ∀ z : K, re (-z) = -re z := by intros; rfl
  re_star : ∀ z : K, re (star z) = re z := by intros; rfl
  im_zero : im (0 : K) = 0 := by intros; rfl
  im_add : ∀ z w : K, im (z + w) = im z + im w := by intros; rfl
  im_sub : ∀ z w : K, im (z - w) = im z - im w := by intros; rfl

attribute [instance 200] RCOps.toFieldOps RCOps.toRNorm RCOps.toAlgebraOps RCOps.toStar
  RCOps.toBEq

namespace RCOps

/-- The complex number that `z` represents: real and imaginary parts read through `toReal`. -/
noncomputable def toComplex {R : outParam (Type u)} {K : Type v} [FieldOps R] [RCOps R K]
    [ToReal R] (z : K) : ℂ :=
  ⟨toReal (RCOps.re z), toReal (RCOps.im z)⟩

/-- The value of `K` that represents the complex number `z` (an arbitrary preimage of
`toReal` on each part if `toReal` is not surjective). -/
noncomputable def ofComplex {R : outParam (Type u)} {K : Type v} [FieldOps R] [RCOps R K]
    [ToReal R] (z : ℂ) : K :=
  RCOps.make (R := R) (K := K) (ToReal.ofReal z.re) (ToReal.ofReal z.im)

section

variable {R : Type u} {K : Type v} [FieldOps R] [RCOps R K]

@[simp]
theorem toComplex_re [ToReal R] (z : K) : (toComplex z).re = toReal (re z) := rfl

@[simp]
theorem toComplex_im [ToReal R] (z : K) : (toComplex z).im = toReal (im z) := rfl

/-- The real part of a loop is the loop of the real parts (`re_add`), from any start. -/
theorem re_foldl_add_init {α : Type*} (l : List α) (t : α → K) (init : K) :
    re (l.foldl (fun acc a => acc + t a) init) =
      l.foldl (fun acc a => acc + re (t a)) (re init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons]; rw [ih, re_add]

/-- The imaginary part of a loop is the loop of the imaginary parts (`im_add`), from any start. -/
theorem im_foldl_add_init {α : Type*} (l : List α) (t : α → K) (init : K) :
    im (l.foldl (fun acc a => acc + t a) init) =
      l.foldl (fun acc a => acc + im (t a)) (im init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons]; rw [ih, im_add]

/-- The real part of a loop from `0` is the loop of the real parts. -/
theorem re_foldl_add {α : Type*} (l : List α) (t : α → K) :
    re (l.foldl (fun acc a => acc + t a) 0) = l.foldl (fun acc a => acc + re (t a)) 0 := by
  rw [re_foldl_add_init, re_zero]

/-- The imaginary part of a loop from `0` is the loop of the imaginary parts. -/
theorem im_foldl_add {α : Type*} (l : List α) (t : α → K) :
    im (l.foldl (fun acc a => acc + t a) 0) = l.foldl (fun acc a => acc + im (t a)) 0 := by
  rw [im_foldl_add_init, im_zero]

end

end RCOps

/-- The laws of a complex pair `K = R × R` (`re` and `im` are the two components) that hold for
every instance, complex floats included, stated literally with default proofs `by intros; rfl`.

They are false on real scalars (`K = R`), so they are not fields of `RCOps`: there `im` is the
constant `+0`, so `im (make a b) = +0 ≠ b`, and `-(+0) = -0` on floats, so `im (-z) = +0` is not
`-im z`. Instances: `Complex64`, `Complex32`, `ℂ`. -/
@[hierarchy_graph algebra_ops]
class ComplexPairOps (R : outParam (Type u)) (K : Type v) [FieldOps R] [RCOps R K] : Prop where
  im_make : ∀ a b : R, RCOps.im (RCOps.make (K := K) a b) = b := by intros; rfl
  im_neg : ∀ z : K, RCOps.im (-z) = -RCOps.im z := by intros; rfl
  im_star : ∀ z : K, RCOps.im (star z) = -RCOps.im z := by intros; rfl

/-- `ComplexOf R C`: `C` is the complex scalar that goes with the real scalar `R`.

A marker class without fields: it makes `C` an output of `R`, while `RCOps R C` stays the
operations class. The intended binder pattern is `{C : Type} [ComplexOf R C] [RCOps R C]`, with
`ComplexOf` first so that it fixes `C`.

`RCOps (R : outParam _) K` determines `R` from `K` and never `K` from `R`; and since
`ROps R` extends `RCOps R R`, a search for `RCOps Float64 ?C` would even pick `C := Float64`.
Instances: `Float64`/`Complex64`, `Float32`/`Complex32`, `ℝ`/`ℂ`. -/
@[hierarchy_graph algebra_ops]
class ComplexOf (R : Type) (C : outParam Type) : Prop

/-- `RealScalarOf X R`: `R` is the real scalar of `X` seen as a real vector space.

A marker class without fields. Which scalar a solver works over is a semantic choice, not
something to infer from the type: on `X = Complex64^[n]` an operator `A : X → X` may be only
real-linear, and then the real solver (`gmres`) is the right one, while a complex-linear `A`
wants the complex one (`gmresc`, see `ComplexScalarOf`). So each solver names the class it needs
and infers its scalar from `X`: `{R : Type} [RealScalarOf X R] [Inner R X]`.

Instances: every real or complex scalar `K` with `RCOps R K` (`Float64`, `Complex64 ↦ Float64`,
`Float32`, `Complex32 ↦ Float32`, `ℝ`, `ℂ ↦ ℝ`, the generic scalar of a `RealModelOps R Rs`),
tensors over a storage scalar with a real scalar (`Data/Tensor/Algebra/ScalarOf.lean`, nested
tensors included) and products whose components agree on `R`. -/
@[hierarchy_graph algebra_ops]
class RealScalarOf (X : Type) (R : outParam Type) : Prop

/-- `ComplexScalarOf X C`: `C` is the complex scalar of `X` seen as a complex vector space.

A marker class without fields, the complex counterpart of `RealScalarOf`; the binder pattern of a
complex solver (`gmresc`) is `{C : Type} [ComplexScalarOf X C] [Inner C X]`. There are instances
only where `X` is complex: a real space (`Float64^[n]`, `ℝ^[n]`, `Float64`) has none, so a complex
solver does not apply to it. `RealScalarOf X R` and `ComplexScalarOf X C` together give
`ComplexOf R C`, by construction of the instances (checked in `Tests/ScalarOf.lean`).

Instances: the complex scalars `C` (`Complex64`, `Complex32`, `ℂ`), tensors over a complex storage
scalar and products of complex components with the same `C`. -/
@[hierarchy_graph algebra_ops]
class ComplexScalarOf (X : Type) (C : outParam Type) : Prop

/-- Every real or complex scalar is its own space over its real scalar. -/
instance instRealScalarOfRCOps {R K : Type} [FieldOps R] [RCOps R K] : RealScalarOf K R := ⟨⟩

/-- A complex scalar is its own complex space. At a real `R`, `ComplexOf R _` yields another type,
so there is no instance at a real scalar. -/
instance instComplexScalarOfRCOps {R C : Type} [FieldOps R] [RCOps R C] [ComplexOf R C] :
    ComplexScalarOf C C := ⟨⟩

/-- Products over the same real scalar. Both components must agree. -/
instance instRealScalarOfProd {X Y R : Type} [RealScalarOf X R] [RealScalarOf Y R] :
    RealScalarOf (X × Y) R := ⟨⟩

/-- Products over the same complex scalar. Both components must agree. -/
instance instComplexScalarOfProd {X Y C : Type} [ComplexScalarOf X C] [ComplexScalarOf Y C] :
    ComplexScalarOf (X × Y) C := ⟨⟩

/-- The laws of the complex-like scalar `K` over the real scalar `R`, which `toReal` identifies
with `ℝ`: the real and imaginary parts `toReal (re z)`, `toReal (im z)` are `K`'s `ℝ`-valued
coordinates (`RCOps.toComplex`). The componentwise laws of `re` (`re_add`, …) are the literal
`RCOps` laws, read through the additive `toReal` (`LawfulRCOps.re_add` and friends below). -/
@[hierarchy_graph algebra_lawful]
class LawfulRCOps {R : outParam (Type u)} (K : Type v) [FieldOps R] [RCOps R K]
    [ToReal R] : Prop extends LawfulNormedFieldOps K where
  toReal_zero : toReal (0 : R) = 0
  toReal_add : ∀ x y : R, toReal (x + y) = toReal x + toReal y
  toReal_neg : ∀ x : R, toReal (-x) = -toReal x
  le_refl : ∀ x : K, RCOps.le x x
  le_trans : ∀ x y z : K, RCOps.le x y → RCOps.le y z → RCOps.le x z
  lt_iff_le_not_ge : ∀ x y : K, RCOps.lt x y ↔ RCOps.le x y ∧ ¬ RCOps.le y x
  le_antisymm : ∀ x y : K, RCOps.le x y → RCOps.le y x → x = y
  star_star : ∀ z : K, star (star z) = z
  star_mul : ∀ z w : K, star (z * w) = star w * star z
  star_add : ∀ z w : K, star (z + w) = star z + star w
  lt_rnorm_lt : ∀ x y : ℝ, 0 ≤ x → x < y → ∃ a : K,
    x < toReal (RNorm.rnorm a) ∧ toReal (RNorm.rnorm a) < y
  /-- Completeness for the metric `toReal (rnorm (x - y))`, stated on sequences. -/
  complete : ∀ u : ℕ → K,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      toReal (RNorm.rnorm (u m - u n)) < ε) →
    ∃ a : K, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      toReal (RNorm.rnorm (u n - a)) < ε
  I_re : toReal (RCOps.re (RCOps.I : K)) = 0
  I_mul_I : (RCOps.I : K) = 0 ∨ (RCOps.I : K) * RCOps.I = -1
  re_add_im_algebraMap : ∀ z : K,
    (AlgebraOps.algebraMap (RCOps.re z) : K) +
      AlgebraOps.algebraMap (RCOps.im z) * RCOps.I = z
  ofReal_im : ∀ r : R, toReal (RCOps.im (RCOps.make (K := K) r 0)) = 0
  /-- Multiplication is complex multiplication of the represented values. -/
  toComplex_mul : ∀ z w : K, RCOps.toComplex (z * w) = RCOps.toComplex z * RCOps.toComplex w
  /-- Not derivable from the `RCOps` laws for a general `K`: `star z = make (re z) (-im z)`, but
  `toReal (im (make a b))` is `toReal b` on complex pairs (`ComplexPairOps.im_make`) and `0` on
  real scalars, where `im` is constant; no law covers both. -/
  conj_im : ∀ z : K, toReal (RCOps.im (star z)) = -toReal (RCOps.im z)
  conj_I : star (RCOps.I : K) = -RCOps.I
  rnorm_sq_eq_def : ∀ z : K, toReal (RNorm.rnorm z) ^ 2 =
    toReal (RCOps.re z) * toReal (RCOps.re z) + toReal (RCOps.im z) * toReal (RCOps.im z)
  mul_im_I : ∀ z : K,
    toReal (RCOps.im z) * toReal (RCOps.im (RCOps.I : K)) = toReal (RCOps.im z)
  le_iff_re_im : ∀ {z w : K}, RCOps.le z w ↔
    toReal (RCOps.re z) ≤ toReal (RCOps.re w) ∧ toReal (RCOps.im z) = toReal (RCOps.im w)
  cexp_eq_ofComplex : ∀ z : K,
    RCOps.cexp z = RCOps.ofComplex (Complex.exp (RCOps.toComplex z))
  csin_eq_ofComplex : ∀ z : K,
    RCOps.csin z = RCOps.ofComplex (Complex.sin (RCOps.toComplex z))
  ccos_eq_ofComplex : ∀ z : K,
    RCOps.ccos z = RCOps.ofComplex (Complex.cos (RCOps.toComplex z))
  cpow_eq_ofComplex : ∀ z w : K,
    RCOps.cpow z w = RCOps.ofComplex (Complex.cpow (RCOps.toComplex z) (RCOps.toComplex w))
  clog_eq_ofComplex : ∀ z : K,
    RCOps.clog z = RCOps.ofComplex (Complex.log (RCOps.toComplex z))
  csqrt_eq_ofComplex : ∀ z : K,
    RCOps.csqrt z = RCOps.ofComplex (complexSqrt (RCOps.toComplex z))
  ctan_eq_ofComplex : ∀ z : K,
    RCOps.ctan z = RCOps.ofComplex (Complex.tan (RCOps.toComplex z))
  csinh_eq_ofComplex : ∀ z : K,
    RCOps.csinh z = RCOps.ofComplex (Complex.sinh (RCOps.toComplex z))
  ccosh_eq_ofComplex : ∀ z : K,
    RCOps.ccosh z = RCOps.ofComplex (Complex.cosh (RCOps.toComplex z))
  ctanh_eq_ofComplex : ∀ z : K,
    RCOps.ctanh z = RCOps.ofComplex (Complex.tanh (RCOps.toComplex z))
  cabs_eq : ∀ z : K, toReal (RCOps.cabs z) = ‖RCOps.toComplex z‖
  carg_eq : ∀ z : K, toReal (RCOps.carg z) = Complex.arg (RCOps.toComplex z)

namespace LawfulRCOps

variable {R : Type u} {K : Type v} [FieldOps R] [RCOps R K] [ToReal R] [LawfulRCOps K]

theorem re_zero : toReal (RCOps.re (0 : K)) = 0 := by
  rw [RCOps.re_zero, toReal_zero (K := K)]

theorem re_add (z w : K) :
    toReal (RCOps.re (z + w)) = toReal (RCOps.re z) + toReal (RCOps.re w) := by
  rw [RCOps.re_add, toReal_add (K := K)]

theorem im_zero : toReal (RCOps.im (0 : K)) = 0 := by
  rw [RCOps.im_zero, toReal_zero (K := K)]

theorem im_add (z w : K) :
    toReal (RCOps.im (z + w)) = toReal (RCOps.im z) + toReal (RCOps.im w) := by
  rw [RCOps.im_add, toReal_add (K := K)]

omit [LawfulRCOps K] in
theorem conj_re (z : K) : toReal (RCOps.re (star z)) = toReal (RCOps.re z) := by
  rw [RCOps.re_star]

omit [LawfulRCOps K] in
theorem ofReal_re_algebraMap (r : R) :
    toReal (RCOps.re (AlgebraOps.algebraMap r : K)) = toReal r := by
  rw [RCOps.algebraMap_eq_make, RCOps.re_make]

theorem ofReal_im_algebraMap (r : R) :
    toReal (RCOps.im (AlgebraOps.algebraMap r : K)) = 0 := by
  rw [RCOps.algebraMap_eq_make, ofReal_im]

theorem mul_re (z w : K) : toReal (RCOps.re (z * w)) =
    toReal (RCOps.re z) * toReal (RCOps.re w) - toReal (RCOps.im z) * toReal (RCOps.im w) :=
  by simpa [RCOps.toComplex] using congrArg Complex.re (toComplex_mul z w)

theorem mul_im (z w : K) : toReal (RCOps.im (z * w)) =
    toReal (RCOps.re z) * toReal (RCOps.im w) + toReal (RCOps.im z) * toReal (RCOps.re w) :=
  by simpa [RCOps.toComplex] using congrArg Complex.im (toComplex_mul z w)

open scoped Bridge in
/-- Not an `RCOps` field: complex floats break it (`star 0 = make 0 (-0)`). -/
theorem star_zero : star (0 : K) = 0 := by
  have h := star_add (0 : K) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

open scoped Bridge in
/-- `star` as an additive homomorphism, so `star` of a `Finset` sum is `map_sum`. -/
def starAddMonoidHom : K →+ K where
  toFun := star
  map_zero' := star_zero
  map_add' := star_add

open scoped Bridge in
@[simp] theorem starAddMonoidHom_apply (z : K) : starAddMonoidHom z = star z := rfl

open scoped Bridge in
/-- `z ↦ toReal (re z)` as an additive homomorphism, so it commutes with `Finset` sums by
`map_sum`. -/
def reAddMonoidHom : K →+ ℝ where
  toFun z := toReal (RCOps.re z)
  map_zero' := re_zero
  map_add' := re_add

open scoped Bridge in
@[simp] theorem reAddMonoidHom_apply (z : K) : reAddMonoidHom z = toReal (RCOps.re z) := rfl

end LawfulRCOps

@[hierarchy_graph algebra_ops]
class ROps (R : Type u) extends FieldOps R, RCOps R R where
  exp : R → R
  sin : R → R
  cos : R → R
  pow : R → R → R
  log : R → R
  sqrt : R → R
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
  /-- Machine precision of the real scalar (unit roundoff scale): generic code tests for zero by
  comparing with `machinePrec * scale`, never with `0`. It is `0` for exact models like `ℝ`. -/
  machinePrec : R
  -- laws that hold for every instance (stated literally; the defaults are `rfl`): a real scalar
  -- is its own complex scalar with zero imaginary part, and the complex functions are the real ones
  im_eq_zero : ∀ x : R, RCOps.im x = 0 := by intros; rfl
  make_eq : ∀ x y : R, RCOps.make x y = x := by intros; rfl
  I_eq_zero : RCOps.I (K := R) = 0 := by intros; rfl
  algebraMap_eq : ∀ x : R, AlgebraOps.algebraMap (R := R) (A := R) x = x := by intros; rfl
  /-- The `ℝ`-action of `AlgebraOps` (not the `Mul.toSMul` that `•` finds first). -/
  smul_eq_mul : ∀ x y : R, (AlgebraOps.toSMul (R := R) (A := R)).smul x y = x * y := by
    intros; rfl
  star_eq : ∀ x : R, star x = x := by intros; rfl
  cabs_eq_abs : ∀ x : R, RCOps.cabs x = abs x := by intros; rfl
  cexp_eq_exp : ∀ x : R, RCOps.cexp x = exp x := by intros; rfl
  csin_eq_sin : ∀ x : R, RCOps.csin x = sin x := by intros; rfl
  ccos_eq_cos : ∀ x : R, RCOps.ccos x = cos x := by intros; rfl
  cpow_eq_pow : ∀ x y : R, RCOps.cpow x y = pow x y := by intros; rfl
  clog_eq_log : ∀ x : R, RCOps.clog x = log x := by intros; rfl
  csqrt_eq_sqrt : ∀ x : R, RCOps.csqrt x = sqrt x := by intros; rfl
  ctan_eq_tan : ∀ x : R, RCOps.ctan x = tan x := by intros; rfl
  csinh_eq_sinh : ∀ x : R, RCOps.csinh x = sinh x := by intros; rfl
  ccosh_eq_cosh : ∀ x : R, RCOps.ccosh x = cosh x := by intros; rfl
  ctanh_eq_tanh : ∀ x : R, RCOps.ctanh x = tanh x := by intros; rfl

attribute [instance 200] ROps.toFieldOps ROps.toRCOps

namespace ROps

/-- `x` is finite: neither infinite nor NaN (`ROps.isFinite x = true`); every value of an exact
model is. The `Prop` form of the `Bool` test, in which the rounding laws are stated. -/
def IsFinite {R : Type u} [ROps R] (x : R) : Prop := ROps.isFinite x = true

/-- `macro_inline` for the same reason as `instDecidableLE` below: `if IsFinite x then …` must
specialize to the `isFinite` test (C `isfinite`) instead of an opaque instance call. -/
@[macro_inline]
instance {R : Type u} [ROps R] (x : R) : Decidable (IsFinite x) :=
  instDecidableEqBool (ROps.isFinite x) true

@[simp] theorem isFinite_eq_true_iff {R : Type u} [ROps R] {x : R} :
    ROps.isFinite x = true ↔ IsFinite x :=
  Iff.rfl

instance instLE {R : Type u} [ROps R] : LE R where
  le := RCOps.le (R := R) (K := R)

instance instLT {R : Type u} [ROps R] : LT R where
  lt := RCOps.lt (R := R) (K := R)

/- `macro_inline`: the compiler never inlines instances in its base phase, where specialization
runs, so a plain (or `@[inline]`) instance stays an opaque call and `x ≤ y` at `R = Float64` boxes
both operands and applies the `decLe` closure. Expanding to the field projection when the code is
converted to LCNF lets specialization reduce it to `Float.decLe`. -/
@[macro_inline]
instance instDecidableLE {R : Type u} [ROps R] : DecidableRel (· ≤ · : R → R → Prop) :=
  RCOps.decLe (R := R) (K := R)

@[macro_inline]
instance instDecidableLT {R : Type u} [ROps R] : DecidableRel (· < · : R → R → Prop) :=
  RCOps.decLt (R := R) (K := R)

/-- The real part of a real scalar is itself (from `make_re_im` and `make_eq`). -/
theorem re_eq {R : Type u} [ROps R] (x : R) : RCOps.re x = x := by
  have h := RCOps.make_re_im (R := R) (K := R) x
  exact (ROps.make_eq _ _).symm.trans h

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
  exp_eq_ofReal : ∀ x : R, ROps.exp x = ToReal.ofReal (Real.exp (toReal x))
  sin_eq_ofReal : ∀ x : R, ROps.sin x = ToReal.ofReal (Real.sin (toReal x))
  cos_eq_ofReal : ∀ x : R, ROps.cos x = ToReal.ofReal (Real.cos (toReal x))
  pow_eq_ofReal : ∀ x y : R, ROps.pow x y = ToReal.ofReal (toReal x ^ toReal y)
  log_eq_ofReal : ∀ x : R, ROps.log x = ToReal.ofReal (Real.log (toReal x))
  sqrt_eq_ofReal : ∀ x : R, ROps.sqrt x = ToReal.ofReal (Real.sqrt (toReal x))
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

namespace LawfulROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulROps R]

theorem toReal_injective : Function.Injective (toReal : R → ℝ) :=
  (LawfulROps.toReal_bijective (R := R)).1

theorem toReal_surjective : Function.Surjective (toReal : R → ℝ) :=
  (LawfulROps.toReal_bijective (R := R)).2

theorem toReal_ofReal (x : ℝ) : toReal (ToReal.ofReal x : R) = x :=
  ToReal.toReal_ofReal toReal_surjective x

theorem ofReal_toReal (x : R) : ToReal.ofReal (toReal x) = x :=
  ToReal.ofReal_toReal toReal_injective x

variable (R) in
/-- The identification of `R` with `ℝ` by `toReal`. -/
noncomputable def requiv : R ≃ ℝ where
  toFun := toReal
  invFun := ToReal.ofReal
  left_inv := ofReal_toReal
  right_inv := toReal_ofReal

omit [LawfulROps R] in
theorem re_eq (x : R) : toReal (RCOps.re x) = toReal x := by
  rw [show RCOps.re x = x from ROps.re_eq x]

theorem im_eq_zero (x : R) : toReal (RCOps.im x) = 0 := by
  rw [show RCOps.im x = 0 from ROps.im_eq_zero x, LawfulRCOps.toReal_zero (K := R)]

theorem toReal_sqrt (x : R) : toReal (ROps.sqrt x) = Real.sqrt (toReal x) := by
  rw [LawfulROps.sqrt_eq_ofReal, toReal_ofReal]

open scoped Bridge in
/-- `toReal` is a ring homomorphism from `R`, with the field structure of `R` from its ops
(`Bridge`), to `ℝ`; so `toReal_one`, `toReal_sub`, `toReal_div` follow. -/
noncomputable def toRealHom : R →+* ℝ where
  toFun := toReal
  map_zero' := LawfulRCOps.toReal_zero (K := R)
  map_add' := LawfulRCOps.toReal_add (K := R)
  map_mul' := toReal_mul
  map_one' := by
    obtain ⟨x, hx⟩ := toReal_surjective (R := R) 1
    have h := toReal_mul x 1
    rw [mul_one, hx, one_mul] at h
    exact h.symm

open scoped Bridge in
theorem toRealHom_apply (x : R) : toRealHom x = toReal x := rfl

open scoped Bridge in
/-- `ToReal.ofReal` as a ring homomorphism `ℝ →+* R`, the inverse of `toRealHom`. -/
noncomputable def ofRealHom : ℝ →+* R where
  toFun := ToReal.ofReal
  map_one' := toReal_injective (by rw [toReal_ofReal]; exact (toRealHom (R := R)).map_one.symm)
  map_mul' x y := toReal_injective (by
    rw [toReal_mul, toReal_ofReal, toReal_ofReal, toReal_ofReal])
  map_zero' := toReal_injective (by rw [toReal_ofReal, LawfulRCOps.toReal_zero (K := R)])
  map_add' x y := toReal_injective (by
    rw [LawfulRCOps.toReal_add (K := R), toReal_ofReal, toReal_ofReal, toReal_ofReal])

open scoped Bridge in
theorem ofRealHom_apply (x : ℝ) : ofRealHom x = (ToReal.ofReal x : R) := rfl

open scoped Bridge in
theorem toReal_one_eq : toReal (1 : R) = 1 := (toRealHom (R := R)).map_one

open scoped Bridge in
theorem toReal_sub (x y : R) : toReal (x - y) = toReal x - toReal y :=
  map_sub (toRealHom (R := R)) x y

open scoped Bridge in
theorem toReal_div (x y : R) : toReal (x / y) = toReal x / toReal y :=
  map_div₀ (toRealHom (R := R)) x y

end LawfulROps

end NumLean
