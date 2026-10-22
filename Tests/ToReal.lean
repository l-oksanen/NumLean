module

public import NumLean

@[expose] public section

/-!
Tests for `ToReal`: the single map from a scalar to `ℝ` that the exact laws are stated through.

On `ℝ` both `toReal` and its inverse `ToReal.ofReal` are the literal identity function, so
`toReal x` and `ToReal.ofReal x` are `x` already at instance transparency and the bridged Mathlib
structures on `ℝ` (`inferRCLike ℝ`) are `ℝ`'s own. The floats take `ToReal.invFunOfZero`.
-/

namespace NumLean.Tests.ToReal

open NumLean

example (x : ℝ) : toReal x = x := by with_reducible_and_instances rfl

example : (inferInstance : ToReal ℝ) = instToRealReal := rfl

example (x : ℝ) : (ToReal.ofReal x : ℝ) = x := rfl

example (x : ℝ) : (ToReal.ofReal x : ℝ) = x := by with_reducible_and_instances rfl

example : inferRCLike ℝ = (inferInstance : RCLike ℝ) := by with_reducible_and_instances rfl

example (x : ℝ) : LawfulROps.requiv ℝ x = x := rfl

example (x : ℝ) : (LawfulROps.requiv ℝ).symm x = x := rfl

example : Function.Bijective (toReal : ℝ → ℝ) := LawfulROps.toReal_bijective (R := ℝ)

example (z : ℂ) : RCOps.toComplex (R := ℝ) z = z := rfl

example (z : ℂ) : (RCOps.ofComplex (R := ℝ) z : ℂ) = z := rfl

end NumLean.Tests.ToReal
