/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.ErrorFree
@[expose] public section

/-!
# Error-free transformations: Fast2Sum, TwoSum, TwoProduct, FMA, magic-number rounding

Generic in `[ROps F] [IEEEBinary F]`, so they hold for `Float64` and `Float32` alike. Each of
`fastTwoSum`, `twoSum`, `twoProd` returns a pair `(s, t)` of floats whose real values satisfy
`toReal s + toReal t = toReal a + toReal b` (resp. `toReal a * toReal b`) **exactly**, with `s`
the rounded result and `t` its rounding error, and `|toReal t| ≤ u |toReal s|` for the unit
roundoff `u = unitRoundoff F`. The algorithms are the textbook ones and are computable (one pass of
`+`, `-`, `*` and `ROps.fma`). They are `@[inline]`, so that at `Float64`/`Float32` the pair
is not allocated and the floats are not boxed (`Benchmarks/FmaBenchmark.lean`: a call of the
generic function is about 7 times slower).

* `fastTwoSum a b` (Dekker, 3 operations): `s = a + b`, `z = s - a`, `t = b - z`. Needs
  `|b| ≤ |a|` (`fastTwoSum_spec`).
* `twoSum a b` (Knuth, 6 operations, branch free): `s = a + b`, `a' = s - b`, `b' = s - a'`,
  `t = (a - a') + (b - b')`. No hypothesis on the order of `a`, `b`. Of its six operations only
  the first two (`s` and `a'`) round; the other four are exact.
* `twoProd a b` (FMA based): `p = a * b`, `e = ROps.fma a b (-p)`. `fma` is exact when the exact
  `a * b + c` is a float (`toReal_fma_of_isBinaryFloat`).
* `roundToIntMagic x = (x + c) - c` with the magic constant `c = 2^(p-1) + 2^(p-2)`: for
  `|x| ≤ 2^(p-2)` the sum lies where the floats are exactly the integers, so the addition rounds
  `x` to a nearest integer and the subtraction is exact (`roundToIntMagic_spec`).

The hypotheses are on `toReal` values (the conventions of `Rounding/Internal/IEEE/Grid.lean`):
operands finite; no overflow; for `twoProd` no underflow of the product,
`exactProductBound F ≤ |a b|` (or `a b = 0`). Fast2Sum and TwoSum are exact **also with
subnormals**: additions in the underflow range are exact, so no hypothesis on the size of the
result is needed.

The other facts are in `NumLean/Rounding/ErrorFreeLemmas.lean`: Fast2Sum under the weaker exponent
condition, the grid facts of TwoSum and TwoProd (`|t| ≤ min |a| |b|`, `|s| ≤ |a| + 2 |b|`, a
common grid `2^k ℤ` is kept, `t` lies below the last bit of `s`), and `roundToIntMagic` off the
ties.
-/

namespace NumLean.IEEEBinary

variable {F : Type} [ROps F] [IEEEBinary F]

/-- **Fast2Sum** (Dekker): `s = a + b`, `t = b - ((a + b) - a)`. -/
@[inline] def fastTwoSum (a b : F) : F × F :=
  let s := a + b
  let z := s - a
  (s, b - z)

/-- **TwoSum** (Knuth), no ordering of the operands. -/
@[inline] def twoSum (a b : F) : F × F :=
  let s := a + b
  let a' := s - b
  let b' := s - a'
  (s, (a - a') + (b - b'))

/-- **TwoProd** with one fused multiply-add: `p = a * b`, `e = ROps.fma a b (-p)`. -/
@[inline] def twoProd (a b : F) : F × F :=
  let p := a * b
  (p, ROps.fma a b (-p))

/-- **Fast2Sum is exact.** For finite `a`, `b` with `|b| ≤ |a|` and no overflow of `a + b`
(`|a + b| ≤ maxFinite F`), the pair `(s, t) = fastTwoSum a b` is finite, `s + t = a + b` exactly,
and `|t| ≤ u |s|`. -/
theorem fastTwoSum_spec {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hord : |toReal b| ≤ |toReal a|) (hover : |toReal a + toReal b| ≤ maxFinite F) :
    let s := (fastTwoSum a b).1
    let t := (fastTwoSum a b).2
    let u := unitRoundoff F
    ROps.IsFinite s ∧ ROps.IsFinite t ∧ toReal s + toReal t = toReal a + toReal b ∧
      |toReal t| ≤ u * |toReal s| :=
  Internal.IEEEBinary.fastTwoSum_spec ha hb hord hover

/-- **TwoSum is exact** (Knuth), for any order of the operands and also with subnormals.
For finite `a`, `b` that are small enough for the intermediate values not to overflow
(`2 |a| ≤ maxFinite F` and `2 |b| ≤ maxFinite F`), the pair `(s, t) = twoSum a b` is finite,
`s + t = a + b` exactly and `|t| ≤ u |s|`. Only `s = a + b` and `a' = s - b` round; `b' = s - a'`,
`a - a'`, `b - b'` and the final sum are exact. -/
theorem twoSum_spec {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hA : 2 * |toReal a| ≤ maxFinite F) (hB : 2 * |toReal b| ≤ maxFinite F) :
    let s := (twoSum a b).1
    let t := (twoSum a b).2
    let u := unitRoundoff F
    ROps.IsFinite s ∧ ROps.IsFinite t ∧ toReal s + toReal t = toReal a + toReal b ∧
      |toReal t| ≤ u * |toReal s| :=
  Internal.IEEEBinary.twoSum_spec ha hb hA hB

/-- `fma` of finite floats whose exact `a * b + c` is a float of the grid, not above `maxFinite`
in magnitude, is computed exactly. -/
theorem toReal_fma_of_isBinaryFloat {a b c : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hc : ROps.IsFinite c)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a * toReal b + toReal c))
    (hbd : |toReal a * toReal b + toReal c| ≤ maxFinite F) :
    ROps.IsFinite (ROps.fma a b c) ∧ toReal (ROps.fma a b c) = toReal a * toReal b + toReal c :=
  Internal.IEEEBinary.toReal_fma_of_isBinaryFloat ha hb hc hy hbd

/-- The smallest product whose rounding error `twoProd` computes exactly, `2^(emin + 2 p - 1)`
(`2⁻⁹⁶⁹` for `Float64`). Below it the error of a product can fall between the subnormals, so it is
not a float; `underflowBound F` (`2^(emin - 1)`) is far too small a threshold: the factors'
exponents have to add up to at least `emin`, and that is guaranteed by the size of the product,
not by its being above half the least subnormal. -/
noncomputable abbrev exactProductBound (F : Type) [ROps F] [IEEEBinary F] : ℝ :=
  2 ^ (emin F + 2 * (precision F : ℤ) - 1)

/-- **TwoProd is exact** (one FMA). For finite `a`, `b` with no overflow of the product
(`|a b| ≤ maxFinite F`) and no underflow of it (`a b = 0` or `exactProductBound F ≤ |a b|`), the pair
`(p, e) = twoProd a b` is finite, `p + e = a b` exactly and `|e| ≤ u |p|`. -/
theorem twoProd_spec {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hover : |toReal a * toReal b| ≤ maxFinite F)
    (hunder : toReal a * toReal b = 0 ∨ exactProductBound F ≤ |toReal a * toReal b|) :
    let p := (twoProd a b).1
    let e := (twoProd a b).2
    let u := unitRoundoff F
    ROps.IsFinite p ∧ ROps.IsFinite e ∧ toReal p + toReal e = toReal a * toReal b ∧
      |toReal e| ≤ u * |toReal p| :=
  Internal.IEEEBinary.twoProd_spec ha hb hover hunder

/-- The magic constant `c = 1.5 · 2^(p-1)` (`6755399441055744` for `Float64`, `12582912` for
`Float32`): `2^(p-1) + 2^(p-2)`, a sum of two exact powers of two. Compute it once outside a loop. -/
def magicConstant (F : Type) [ROps F] [IEEEBinary F] : F :=
  twoPow F ((precision F : ℤ) - 1) + twoPow F ((precision F : ℤ) - 2)

/-- **Round to the nearest integer with the magic number**: `(x + c) - c`. -/
def roundToIntMagic (x : F) : F := (x + magicConstant F) - magicConstant F

/-- **`roundToIntMagic` rounds to the nearest integer, exactly.** For a finite `x` with
`|x| ≤ 2^(p-2)` (the range is sharp, see `IsNearestFloat.magic_round`), and `2^p` a finite float
(`TwoPowInRange F p`, true for every IEEE format), the result is finite, it is an integer `n` with
`|n| ≤ 2^(p-2)`, and **`n` is a nearest integer to `x`**: `|n - x| ≤ |m - x|` for every integer `m`.

*Ties.* If `x = m + 1/2` the two integers `m`, `m + 1` are equally near and the theorem allows
either; in IEEE arithmetic (round to nearest even) the sum is rounded to an even float, and since
`c` is even (`p ≥ 3`) the result is the **even** one of the two (`0.5 ↦ 0`, `1.5 ↦ 2`, `2.5 ↦ 2`,
`-0.5 ↦ 0`; checked in `Tests/Rounding/IEEEErrorFree.lean`). This is the C `rint` / `roundeven`, not the
library's `ROps.round`, which rounds ties away from zero: they agree exactly off the ties
(`toReal_roundToIntMagic_of_not_tie`). -/
theorem roundToIntMagic_spec {x : F} (hx : ROps.IsFinite x) (h2p : TwoPowInRange F (precision F))
    (hrange : |toReal x| ≤ 2 ^ ((precision F : ℤ) - 2)) :
    ROps.IsFinite (roundToIntMagic x) ∧ ∃ n : ℤ, toReal (roundToIntMagic x) = n ∧
      |(n : ℝ)| ≤ 2 ^ ((precision F : ℤ) - 2) ∧
      ∀ m : ℤ, |(n : ℝ) - toReal x| ≤ |(m : ℝ) - toReal x| :=
  Internal.IEEEBinary.roundToIntMagic_spec hx h2p hrange

end NumLean.IEEEBinary
