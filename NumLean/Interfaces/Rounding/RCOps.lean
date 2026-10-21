module

public import NumLean.Interfaces.Rounding.ROps
public import NumLean.Mathlib.Rounding.Gamma

@[expose] public section

/-!
# Complex scalars through `re`/`im`

`LawfulRoundingRCOps K` states the facts about a complex scalar type `K` over the real scalar `R`
that hold for every IEEE evaluation. Addition, subtraction, negation and conjugation act
componentwise, so they are exact equations at `R`. Multiplication is stated as **bounds only**:
the exact formula `re (z * w) = re z * re w - im z * im w` would fix an evaluation without FMA.
The bounds `Rounding.gamma u 2 * (|ac| + |bd|) + 2 (1 + u) η` hold with or without FMA: an FMA
evaluation errs by at most `u|ac| + (2u + u²)|bd| + (2 + u) η`.
-/

namespace NumLean

universe u v

/-- Componentwise laws of a complex scalar `K` over `R`; `toComplex` is defined from `re`/`im`. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingRCOps {R : outParam (Type u)} (K : Type v) [ROps R] [ToReal R]
    [RCOps R K] : Prop where
  re_zero : RCOps.re (R := R) (0 : K) = 0
  im_zero : RCOps.im (R := R) (0 : K) = 0
  re_make : ∀ x y : R, RCOps.re (R := R) (RCOps.make (R := R) (K := K) x y) = x
  im_make : ∀ x y : R, RCOps.im (R := R) (RCOps.make (R := R) (K := K) x y) = y
  re_add : ∀ z w : K, RCOps.re (R := R) (z + w) = RCOps.re (R := R) z + RCOps.re (R := R) w
  im_add : ∀ z w : K, RCOps.im (R := R) (z + w) = RCOps.im (R := R) z + RCOps.im (R := R) w
  re_sub : ∀ z w : K, RCOps.re (R := R) (z - w) = RCOps.re (R := R) z - RCOps.re (R := R) w
  im_sub : ∀ z w : K, RCOps.im (R := R) (z - w) = RCOps.im (R := R) z - RCOps.im (R := R) w
  re_neg : ∀ z : K, RCOps.re (R := R) (-z) = -RCOps.re (R := R) z
  im_neg : ∀ z : K, RCOps.im (R := R) (-z) = -RCOps.im (R := R) z
  re_star : ∀ z : K, RCOps.re (R := R) (star z) = RCOps.re (R := R) z
  im_star : ∀ z : K, RCOps.im (R := R) (star z) = -RCOps.im (R := R) z
  isFinite_of_isFinite_re_mul : ∀ z w : K, ROps.isFinite (RCOps.re (R := R) (z * w)) = true →
    ROps.isFinite (RCOps.re (R := R) z) = true ∧ ROps.isFinite (RCOps.im (R := R) z) = true ∧
    ROps.isFinite (RCOps.re (R := R) w) = true ∧ ROps.isFinite (RCOps.im (R := R) w) = true
  isFinite_of_isFinite_im_mul : ∀ z w : K, ROps.isFinite (RCOps.im (R := R) (z * w)) = true →
    ROps.isFinite (RCOps.re (R := R) z) = true ∧ ROps.isFinite (RCOps.im (R := R) z) = true ∧
    ROps.isFinite (RCOps.re (R := R) w) = true ∧ ROps.isFinite (RCOps.im (R := R) w) = true
  re_mul_error_le : ∀ z w : K, ROps.isFinite (RCOps.re (R := R) (z * w)) = true →
    |toReal (RCOps.re (R := R) (z * w)) -
        (toReal (RCOps.re (R := R) z) * toReal (RCOps.re (R := R) w) -
          toReal (RCOps.im (R := R) z) * toReal (RCOps.im (R := R) w))| ≤
      Rounding.gamma (unitRoundoff R) 2 *
          (|toReal (RCOps.re (R := R) z) * toReal (RCOps.re (R := R) w)| +
            |toReal (RCOps.im (R := R) z) * toReal (RCOps.im (R := R) w)|) +
        2 * (1 + unitRoundoff R) * underflowBound R
  im_mul_error_le : ∀ z w : K, ROps.isFinite (RCOps.im (R := R) (z * w)) = true →
    |toReal (RCOps.im (R := R) (z * w)) -
        (toReal (RCOps.re (R := R) z) * toReal (RCOps.im (R := R) w) +
          toReal (RCOps.im (R := R) z) * toReal (RCOps.re (R := R) w))| ≤
      Rounding.gamma (unitRoundoff R) 2 *
          (|toReal (RCOps.re (R := R) z) * toReal (RCOps.im (R := R) w)| +
            |toReal (RCOps.im (R := R) z) * toReal (RCOps.re (R := R) w)|) +
        2 * (1 + unitRoundoff R) * underflowBound R

end NumLean
