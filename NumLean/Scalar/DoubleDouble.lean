/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.ErrorFreeLemmas

/-!
# Double-double numbers

Tier 1: the type and its operations. The specifications of the operations are in
`NumLean/Scalar/DoubleDouble/Spec.lean`; lemmas used by the proofs and by clients are in
`NumLean/Scalar/DoubleDoubleLemmas.lean`; the proofs are in
`NumLean/Scalar/Internal/DoubleDouble/{Add,Mul}.lean`.

A double-double `x = ⟨hi, lo⟩` is an unevaluated sum of two floats, with exact value
`toReal hi + toReal lo`; it carries about twice the precision of `F`. The invariant
(`DoubleDouble.IsNormalized`) is the *double-word number* of Joldes–Muller–Popescu 2017: both
parts are finite and `hi` is a nearest float of `hi + lo` (ties any way). It implies
`|lo| ≤ u |hi|` for the unit roundoff `u` of `F`.

Generic in `[ROps F] [IEEEBinary F]`, so it holds for `Float64` and `Float32` alike.
`DoubleDouble F` gets no `ROps`, law-class or notation instances; the operations are plain
functions. They are `@[inline]`, so that at `Float64`/`Float32` the pair is not allocated.

* `ofFloat a = ⟨a, 0⟩`.
* `normalize x`: Fast2Sum of the two parts. Exact for `|lo| ≤ |hi|` (`normalize_spec`) and under
  the exponent condition of Fast2Sum (`normalize_spec_of_exponent_le`).
* `add x y`: the accurate `AccurateDWPlusDW` of Joldes–Muller–Popescu 2017 (Algorithm 6), not the
  sloppy variant (which has no relative bound when the high parts cancel). With `x = ⟨a, α⟩`,
  `y = ⟨b, β⟩`: `(sh, sl) = twoSum a b`, `(th, tl) = twoSum α β`, `c = sl + th`,
  `(vh, vl) = fastTwoSum sh c`, `w = tl + vl`, and the result is `normalize ⟨vh, w⟩`. For normalized
  arguments with `2 (|a| + |b|) ≤ maxFinite F` and `3 ≤ p` the result is normalized and
  `|z - (x + y)| ≤ 5 u² / (1 - 4 u) · |x + y|` (`add_spec`; no underflow hypothesis, additions
  are exact in the subnormal range). JMP 2017 prove `3 u² / (1 - 4 u)` (their worst case, tested
  in `Tests/Scalar/DoubleDouble.lean`, reaches `≈ 3 u²`); the standard-model bookkeeping here does not use
  that the roundings of `c` and `w` partly cancel, which costs about `2 u²`.
* `mulF x y`: double-double times float, `DWTimesFP3` (Algorithm 9): `(ch, cl1) = twoProd a y`
  (one FMA), `cl3 = ROps.fma α y cl1` (one FMA) and `normalize ⟨ch, cl3⟩`. For a normalized `x` and a
  finite `y` with `2 |a y| ≤ maxFinite F` and `a y = 0 ∨ productBound F ≤ |a y|` the result is
  normalized and `|z - x y| ≤ 2 u² / (1 - u)² · |x y|` (`mulF_spec`). The constant `≈ 2u²` is the
  one cited for Algorithm 9 of Joldes–Muller–Popescu (from library documentation, not re-derived
  from their text); the only gap to it is the factor `(1-u)⁻²`. The hypotheses are explicit and on
  the exact values, where JMP only assume that no underflow or overflow occurs.
* `mul x y`: double-double times double-double, `DWTimesDW3` (Algorithm 12): `twoProd` of the high
  parts, the cross terms `α β`, `a β`, `α b` through one multiplication and two FMAs, then
  `cl1 + cl2` and `normalize`. `mul_spec` (hypotheses `3 ≤ p`, `hover`, `hunder` on the product of
  the high parts) gives `|z - x y| ≤ 6 u² / (1 - 4 u) |x y|`. JMP 2017 state `5 u²` for it
  (Muller–Rideau 2022 improve it); the bookkeeping here gives `6 u² / (1 - 4 u)`, about one `u²`
  above JMP and two above Muller–Rideau.
* `productBound F = 2^(emin + 3 p - 1)` (`2⁻⁹¹⁶` for `Float64`, `2⁻⁷⁸` for `Float32`) is the
  no-underflow threshold of the products.

The pure-ℝ error analysis of the three operations is in
`NumLean/Mathlib/Rounding/DoubleWord.lean`.
-/

@[expose] public section

namespace NumLean

open IEEEBinary

/-- A double-double: the unevaluated sum `hi + lo`. -/
structure DoubleDouble (F : Type) where
  hi : F
  lo : F

namespace DoubleDouble

variable {F : Type} [ROps F] [IEEEBinary F]

/-- A float as a double-double. -/
@[inline] def ofFloat (a : F) : DoubleDouble F := ⟨a, 0⟩

/-- The exact value `hi + lo`. -/
noncomputable def eval (x : DoubleDouble F) : ℝ :=
  NumLean.toReal x.hi + NumLean.toReal x.lo

/-- Double-word number: finite parts, and `hi` is a nearest float of `hi + lo`. -/
def IsNormalized (x : DoubleDouble F) : Prop :=
  ROps.IsFinite x.hi ∧ ROps.IsFinite x.lo ∧
    Rounding.IsNearestFloat (precision F) (emin F) x.eval (toReal x.hi)

/-- Renormalization with Fast2Sum. Needs `|lo| ≤ |hi|` (`normalize_spec`). -/
@[inline] def normalize (x : DoubleDouble F) : DoubleDouble F :=
  let st := fastTwoSum x.hi x.lo
  ⟨st.1, st.2⟩

/-- Double-double plus double-double (JMP 2017, Algorithm 6, `AccurateDWPlusDW`). -/
@[inline] def add (x y : DoubleDouble F) : DoubleDouble F :=
  let s := twoSum x.hi y.hi
  let t := twoSum x.lo y.lo
  let c := s.2 + t.1
  let v := fastTwoSum s.1 c
  let w := t.2 + v.2
  normalize ⟨v.1, w⟩

/-- The no-underflow threshold of `mulF`: `2^(emin + 3 p - 1)`, which is `2⁻⁹¹⁶` for `Float64` and
`2⁻⁷⁸` for `Float32`. It equals `η / u³` (`underflowBound_eq_productBound`): for `|a y|` at least
this, the absolute underflow error `η` of the low-order rounding is at most `u³ |a y|`. -/
noncomputable abbrev productBound (F : Type) [ROps F] [IEEEBinary F] : ℝ :=
  2 ^ (emin F + 3 * (precision F : ℤ) - 1)

/-- Double-double times float (JMP 2017, Algorithm 9). -/
@[inline] def mulF (x : DoubleDouble F) (y : F) : DoubleDouble F :=
  let p := twoProd x.hi y
  normalize ⟨p.1, ROps.fma x.lo y p.2⟩

/-- Double-double times double-double (JMP 2017, Algorithm 12, `DWTimesDW3`). With `x = ⟨a, α⟩`,
`y = ⟨b, β⟩`: `(ch, cl1) = twoProd a b`, `tl0 = α β`, `tl1 = ROps.fma a β tl0`,
`cl2 = ROps.fma α b tl1`, `cl3 = cl1 + cl2`, and the result is `normalize ⟨ch, cl3⟩`. -/
@[inline] def mul (x y : DoubleDouble F) : DoubleDouble F :=
  let p := twoProd x.hi y.hi
  let tl0 := x.lo * y.lo
  let tl1 := ROps.fma x.hi y.lo tl0
  let cl2 := ROps.fma x.lo y.hi tl1
  let cl3 := p.2 + cl2
  normalize ⟨p.1, cl3⟩

end DoubleDouble

end NumLean
