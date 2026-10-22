module

public import NumLean.Interfaces.Rounding.ROps
public import NumLean.Mathlib.Rounding.Gamma

@[expose] public section

/-!
# Complex scalars through `re`/`im`

`LawfulRoundingRCOps K` states the facts about a complex scalar type `K` over the real scalar `R`
that hold for every IEEE evaluation and are not literal equations. Addition, subtraction, negation
and conjugation act componentwise; these exact equations at `R` are fields of `RCOps` (`re_add`,
`im_sub`, …) and of `ComplexPairOps` (`im_neg`, `im_star`, `im_make`). Multiplication is stated
as **bounds only**: the exact formula `re (z * w) = re z * re w - im z * im w` would fix an
evaluation without FMA.
The bounds `Rounding.gamma u 2 * (|ac| + |bd|) + 2 (1 + u) η` hold with or without FMA: an FMA
evaluation errs by at most `u|ac| + (2u + u²)|bd| + (2 + u) η`.
-/

namespace NumLean

universe u v

/-- The rounding laws of complex multiplication on a complex scalar `K` over `R`, componentwise
through `re`/`im`: finiteness of the parts and the error bounds of `re (z * w)` and `im (z * w)`. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingRCOps {R : outParam (Type u)} (K : Type v) [ROps R] [ToReal R]
    [RCOps R K] : Prop where
  isFinite_of_isFinite_re_mul : ∀ z w : K, ROps.isFinite (RCOps.re (z * w)) = true →
    ROps.isFinite (RCOps.re z) = true ∧ ROps.isFinite (RCOps.im z) = true ∧
    ROps.isFinite (RCOps.re w) = true ∧ ROps.isFinite (RCOps.im w) = true
  isFinite_of_isFinite_im_mul : ∀ z w : K, ROps.isFinite (RCOps.im (z * w)) = true →
    ROps.isFinite (RCOps.re z) = true ∧ ROps.isFinite (RCOps.im z) = true ∧
    ROps.isFinite (RCOps.re w) = true ∧ ROps.isFinite (RCOps.im w) = true
  re_mul_error_le : ∀ z w : K, ROps.isFinite (RCOps.re (z * w)) = true →
    |toReal (RCOps.re (z * w)) -
        (toReal (RCOps.re z) * toReal (RCOps.re w) -
          toReal (RCOps.im z) * toReal (RCOps.im w))| ≤
      Rounding.gamma (unitRoundoff R) 2 *
          (|toReal (RCOps.re z) * toReal (RCOps.re w)| +
            |toReal (RCOps.im z) * toReal (RCOps.im w)|) +
        2 * (1 + unitRoundoff R) * underflowBound R
  im_mul_error_le : ∀ z w : K, ROps.isFinite (RCOps.im (z * w)) = true →
    |toReal (RCOps.im (z * w)) -
        (toReal (RCOps.re z) * toReal (RCOps.im w) +
          toReal (RCOps.im z) * toReal (RCOps.re w))| ≤
      Rounding.gamma (unitRoundoff R) 2 *
          (|toReal (RCOps.re z) * toReal (RCOps.im w)| +
            |toReal (RCOps.im z) * toReal (RCOps.re w)|) +
        2 * (1 + unitRoundoff R) * underflowBound R

end NumLean
