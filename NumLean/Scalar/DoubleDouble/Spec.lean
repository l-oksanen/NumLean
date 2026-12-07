/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Internal.DoubleDouble.Add
public import NumLean.Scalar.Internal.DoubleDouble.Mul

/-!
# Specifications of the double-double operations

Tier 1: the statements of the accuracy of `DoubleDouble.normalize`, `DoubleDouble.add`,
`DoubleDouble.mulF` and `DoubleDouble.mul` (`NumLean/Scalar/DoubleDouble.lean`), with the error
constants and their hypotheses described there. All of them say that the result is normalized and
give a relative error bound in terms of the unit roundoff `u = unitRoundoff F`:

* `normalize_spec`: exact, for `|lo| ≤ |hi|`;
* `add_spec`: `5 u² / (1 - 4 u)`, for `3 ≤ p` and no overflow;
* `mulF_spec`: `2 u² / (1 - u)²`, for no overflow and no underflow of the product;
* `mul_spec`: `6 u² / (1 - 4 u)`, for `3 ≤ p`, no overflow and no underflow of the high product.

`add_spec` combines the two cases `add_spec_of_isBinaryFloat` and `add_spec_of_not_isBinaryFloat`
(`NumLean/Scalar/Internal/DoubleDouble/Add.lean`); the other three are the namesakes in
`NumLean.Internal.DoubleDouble` of `NumLean/Scalar/Internal/DoubleDouble/{Add,Mul}.lean`.
-/

@[expose] public section

namespace NumLean

open IEEEBinary

namespace DoubleDouble


open NumLean.DoubleDouble.Lemmas
variable {F : Type} [ROps F] [IEEEBinary F]

/-- `normalize` is exact on a pair with `|lo| ≤ |hi|`, and the result is normalized. -/
theorem Lemmas.normalize_spec {x : DoubleDouble F} (hhi : ROps.IsFinite x.hi) (hlo : ROps.IsFinite x.lo)
    (hord : |toReal x.lo| ≤ |toReal x.hi|) (hover : |x.eval| ≤ maxFinite F) :
    (normalize x).IsNormalized ∧ (normalize x).eval = x.eval :=
  Internal.DoubleDouble.normalize_spec hhi hlo hord hover


/-- **`add` is accurate to `5 u² / (1 - 4 u)`** (JMP 2017, Algorithm 6). For normalized
`x = ⟨a, α⟩`, `y = ⟨b, β⟩` with no overflow (`2 (|a| + |b|) ≤ maxFinite F`) and `3 ≤ p`,
`z = x.add y` is normalized and `|z - (x + y)| ≤ 5 u² / (1 - 4 u) · |x + y|`, for the unit
roundoff `u = unitRoundoff F`. No underflow hypothesis. The two cases, `a + b` a float or not, are
`add_spec_of_isBinaryFloat` and `add_spec_of_not_isBinaryFloat`. -/
theorem Lemmas.add_spec (hp : 3 ≤ precision F) {x y : DoubleDouble F} (hx : x.IsNormalized)
    (hy : y.IsNormalized) (hover : 2 * (|toReal x.hi| + |toReal y.hi|) ≤ maxFinite F) :
    let z := x.add y
    let u := unitRoundoff F
    z.IsNormalized ∧
      |z.eval - (x.eval + y.eval)| ≤ 5 * u ^ 2 / (1 - 4 * u) * |x.eval + y.eval| := by
  by_cases hex : Rounding.IsBinaryFloat (precision F) (emin F) (toReal x.hi + toReal y.hi)
  · exact add_spec_of_isBinaryFloat hp hx hy hover hex
  · exact add_spec_of_not_isBinaryFloat hp hx hy hover hex

/-- **`mulF` is accurate to `2 u² / (1 - u)²`.** For a normalized `x = ⟨a, α⟩` and a finite `y`
with no overflow (`2 |a y| ≤ maxFinite F`) and no underflow of the product (`a y = 0` or
`productBound F ≤ |a y|`), `z = x.mulF y` is normalized and
`|z - x y| ≤ 2 u² / (1 - u)² · |x y|`, for the unit roundoff `u = unitRoundoff F`. -/
theorem Lemmas.mulF_spec {x : DoubleDouble F} {y : F} (hx : x.IsNormalized) (hy : ROps.IsFinite y)
    (hover : 2 * |toReal x.hi * toReal y| ≤ maxFinite F)
    (hunder : toReal x.hi * toReal y = 0 ∨ productBound F ≤ |toReal x.hi * toReal y|) :
    let z := x.mulF y
    let u := unitRoundoff F
    z.IsNormalized ∧ |z.eval - x.eval * toReal y| ≤ 2 * u ^ 2 / (1 - u) ^ 2 * |x.eval * toReal y| :=
  Internal.DoubleDouble.mulF_spec hx hy hover hunder

/-- **`mul` is accurate to `6 u² / (1 - 4 u)`.** For normalized `x = ⟨a, α⟩`, `y = ⟨b, β⟩` with
no overflow (`2 |a b| ≤ maxFinite F`) and no underflow of the high product (`a b = 0` or
`productBound F ≤ |a b|`), `z = x.mul y` is normalized and
`|z - x y| ≤ 6 u² / (1 - 4 u) · |x y|`, for the unit roundoff `u = unitRoundoff F`; `3 ≤ p` makes
`1 - 4 u` positive and `|cl3| ≤ |ch|`.

JMP 2017 state `5 u²` for this algorithm (Muller–Rideau 2022 improve it); the constant here
(`≈ 6 u²`) is what the standard-model bookkeeping of `Rounding.dwTimesDW3_bound_tl0`–`_cl3` gives, about one `u²`
above theirs (not re-derived from their text). -/
theorem Lemmas.mul_spec (hp : 3 ≤ precision F) {x y : DoubleDouble F} (hx : x.IsNormalized)
    (hy : y.IsNormalized) (hover : 2 * |toReal x.hi * toReal y.hi| ≤ maxFinite F)
    (hunder : toReal x.hi * toReal y.hi = 0 ∨ productBound F ≤ |toReal x.hi * toReal y.hi|) :
    let z := x.mul y
    let u := unitRoundoff F
    z.IsNormalized ∧ |z.eval - x.eval * y.eval| ≤ 6 * u ^ 2 / (1 - 4 * u) * |x.eval * y.eval| :=
  Internal.DoubleDouble.mul_spec hp hx hy hover hunder

end DoubleDouble

end NumLean
