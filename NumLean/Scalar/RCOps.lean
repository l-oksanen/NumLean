module

public import NumLean.Algebra.Normed
public import NumLean.Mathlib.Analysis.SpecialFunctions.Reference
public import NumLean.Scalar.ToReal

/-!
# Operations of a real or complex scalar

Tier 1. `RCOps R K` is the data of a real or complex scalar `K` over its real scalar `R`: the field
operations, the norm, the algebra map, `star`, the order, the constructor `make` and the parts `re`
and `im`, and the complex functions (`cexp`, `clog`, `cpow`, `cabs`, `carg`, …). It states only the
laws of the data that hold for floats too. `ComplexPairOps` says that `im` returns what `make` was
given (complex pairs, not real scalars). `LawfulRCOps` is the exact model: `toReal` identifies the
parts with the coordinates of a complex number and every function is the complex one.
`RCOps.toComplex` and `RCOps.ofComplex` are the translations to `ℂ`.

The real scalars `ROps` are in `NumLean/Scalar/ROps.lean`, the markers `RealScalarOf` and
`ComplexScalarOf` in `NumLean/Scalar/ScalarOf.lean`, the lemmas on `LawfulRCOps` in
`NumLean/Scalar/RCOpsLemmas.lean` and the connection to Mathlib's `RCLike` in
`NumLean/Scalar/Bridge/RCLike.lean`.
-/

@[expose] public section

namespace NumLean

/-- The operations of a real or complex scalar `K` over its real scalar `R`, whose arithmetic
`[FieldOps R]` is a parameter (for `ROps R`, `K = R`, it is the `FieldOps R` parent).

Besides the data, the class states only the laws of the data, the interaction of `make`, `re` and
`im`, with default proofs `by intros; rfl`. Laws of the arithmetic functions are never fields here,
even where they hold literally: they fix an evaluation, and signed zeros make them differ between
real and complex scalars. They are in `LawfulRCOps` and `LawfulRoundingRCOps`. -/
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
  -- laws of the data (stated literally; the defaults are `rfl`)
  re_make : ∀ a b : R, re (make a b) = a := by intros; rfl
  make_re_im : ∀ z : K, make (re z) (im z) = z := by intros; rfl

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

end

end RCOps

/-- A complex pair `K = R × R`: `re` and `im` are the two components, so `im` returns what `make`
was given. False on real scalars (`K = R`), where `im` is the constant `+0`, so it is not a field
of `RCOps`; the class also keeps the real-action kernels off real tensors. Instances: `Complex64`,
`Complex32`, `ℂ`. -/
@[hierarchy_graph algebra_ops]
class ComplexPairOps (R : outParam (Type u)) (K : Type v) [FieldOps R] [RCOps R K] : Prop where
  im_make : ∀ a b : R, RCOps.im (RCOps.make (K := K) a b) = b := by intros; rfl

/-- The laws of the complex-like scalar `K` over the real scalar `R`, which `toReal` identifies
with `ℝ`: the real and imaginary parts `toReal (re z)`, `toReal (im z)` are `K`'s `ℝ`-valued
coordinates (`RCOps.toComplex`). -/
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
  re_zero : toReal (RCOps.re (0 : K)) = 0
  re_add : ∀ z w : K, toReal (RCOps.re (z + w)) = toReal (RCOps.re z) + toReal (RCOps.re w)
  im_zero : toReal (RCOps.im (0 : K)) = 0
  im_add : ∀ z w : K, toReal (RCOps.im (z + w)) = toReal (RCOps.im z) + toReal (RCOps.im w)
  ofReal_re_algebraMap : ∀ r : R, toReal (RCOps.re (AlgebraOps.algebraMap r : K)) = toReal r
  ofReal_im_algebraMap : ∀ r : R, toReal (RCOps.im (AlgebraOps.algebraMap r : K)) = 0
  /-- Multiplication is complex multiplication of the represented values. -/
  toComplex_mul : ∀ z w : K, RCOps.toComplex (z * w) = RCOps.toComplex z * RCOps.toComplex w
  conj_re : ∀ z : K, toReal (RCOps.re (star z)) = toReal (RCOps.re z)
  /-- Read through `toReal`, it holds at real and complex scalars alike: `-0` and `+0` are both
  `0`. -/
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

end NumLean
