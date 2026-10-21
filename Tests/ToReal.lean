module

public import NumLean

@[expose] public section

/-!
Tests for `ToReal`: the single map from a scalar to `ℝ` that the exact laws are stated through.

On `ℝ` it is the literal identity function `⟨fun x => x⟩`, so `toReal x` is `x` already at instance
transparency and the bridged Mathlib structures on `ℝ` are `ℝ`'s own. Its inverse `ToReal.ofReal`
is `Function.invFun toReal`, which is *not* the identity definitionally; the rewriting lemma
`ToReal.ofReal_real` and the equivalence `LawfulROps.requiv` recover it propositionally.
-/

namespace NumLean.Tests.ToReal

open NumLean

example (x : ℝ) : toReal x = x := by with_reducible_and_instances rfl

example : (inferInstance : ToReal ℝ) = instToRealReal := rfl

example (x : ℝ) : (ToReal.ofReal x : ℝ) = x := ToReal.ofReal_real x

example (x : ℝ) : LawfulROps.requiv ℝ x = x := rfl

example (x : ℝ) : (LawfulROps.requiv ℝ).symm x = x := ToReal.ofReal_real x

example : Function.Bijective (toReal : ℝ → ℝ) := LawfulROps.toReal_bijective (R := ℝ)

example (z : ℂ) : RCOps.toComplex (R := ℝ) z = z := rfl

example (z : ℂ) : (RCOps.ofComplex (R := ℝ) z : ℂ) = z := by
  simp only [RCOps.ofComplex, ToReal.ofReal_real]
  apply Complex.ext <;> simp [RCOps.make]

end NumLean.Tests.ToReal
