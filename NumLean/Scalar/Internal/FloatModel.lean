/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Float.Model.Unpacked.Operations
public import Init.Data.Float.Model.Unpacked.Round

/-!
# The `Float.Model` functions run by the `ROps` instances of `Float64` and `Float32`

The `Float.Model` functions and helpers that the `ROps` instances of `Float64` and `Float32` run:
`UnpackedFloat.ofRat` (rationals to floats), `IEEEBinary.ofUnpacked₁` (apply a model function to a
packed float), the integer functions `UnpackedFloat.floorInt`/`ceilInt`/`roundInt` and the IEEE 754
`roundToIntegral*` operations `floorToIntegral`/`ceilToIntegral`/`roundToIntegral`, and
`IEEEBinary.cellIndex`.

Their correctness facts are in `NumLean/Rounding/Internal/IEEE/`.
-/

@[expose] public section

namespace Float.Model.UnpackedFloat

/-- Correctly rounded conversion of a rational to the IEEE format `spec` (round to nearest, ties
to even), in core's logical float model.

`|q.num| / q.den` is one big-integer division of the model (`UnpackedFloat.div`, the same routine
core's `Float.ofScientific` uses for decimal literals with a negative exponent): the numerator is
shifted so that the quotient carries all mantissa bits, the remainder gives the round/sticky
information, and the rounding step handles subnormals. Edge cases: `0` gives `+0`; magnitudes
beyond the largest finite value give `±∞`; magnitudes below half the smallest subnormal give a
signed zero (`-0` for negative `q`). -/
def ofRat (spec : Format) (q : Rat) : UnpackedFloat :=
  if h : q.num = 0 then
    .zero .positive
  else
    UnpackedFloat.div spec
      (.finite (if q.num < 0 then .negative else .positive) q.num.natAbs 0 (Int.natAbs_pos.2 h))
      (.finite .positive q.den 0 q.den_pos)

/-- The integer floor `⌊x⌋` of an unpacked float; `0` for zero, `±∞` and `NaN`. -/
def floorInt : UnpackedFloat → Int
  | .finite s m e _ =>
    if 0 ≤ e then s.apply m * 2 ^ e.toNat else s.apply m / (2 ^ (-e).toNat : Nat)
  | _ => 0

/-- The integer ceiling `⌈x⌉` of an unpacked float; `0` for zero, `±∞` and `NaN`. -/
def ceilInt : UnpackedFloat → Int
  | .finite s m e _ =>
    if 0 ≤ e then s.apply m * 2 ^ e.toNat else -(-s.apply m / (2 ^ (-e).toNat : Nat))
  | _ => 0

/-- The integer nearest to an unpacked float, ties away from zero (C `round`); `0` for zero, `±∞`
and `NaN`. -/
def roundInt : UnpackedFloat → Int
  | .finite s m e _ =>
    if 0 ≤ e then s.apply m * 2 ^ e.toNat
    else s.apply ((2 * m + 2 ^ (-e).toNat) / 2 ^ ((-e).toNat + 1))
  | _ => 0

/-- IEEE 754 `roundToIntegral` towards `-∞`. A finite float with a non-negative exponent is already
integral and is returned unchanged; a zero result keeps the sign of the argument. Zero, infinities
and `NaN` are returned unchanged. -/
def floorToIntegral (spec : Format) : UnpackedFloat → UnpackedFloat
  | x@(.finite s _ e _) => if 0 ≤ e then x else normalize spec x.floorInt 0 s
  | x => x

/-- IEEE 754 `roundToIntegral` towards `+∞`; see `floorToIntegral`. -/
def ceilToIntegral (spec : Format) : UnpackedFloat → UnpackedFloat
  | x@(.finite s _ e _) => if 0 ≤ e then x else normalize spec x.ceilInt 0 s
  | x => x

/-- IEEE 754 `roundToIntegral` to nearest, ties away from zero; see `floorToIntegral`. -/
def roundToIntegral (spec : Format) : UnpackedFloat → UnpackedFloat
  | x@(.finite s _ e _) => if 0 ≤ e then x else normalize spec x.roundInt 0 s
  | x => x

end Float.Model.UnpackedFloat

namespace NumLean.IEEEBinary

open Float.Model (UnpackedFloat)

/-- Apply the model function `f` to the unpacked `x` and pack the result. -/
@[inline] def ofUnpacked₁ {F α β : Type} (unpack : F → UnpackedFloat) (pack : α → β)
    (f : UnpackedFloat → α) (x : F) : β :=
  pack (f (unpack x))

/-- The cell index `⌊x⌋` clamped to `[0, n]`, written once for every IEEE binary type: `NaN` and
`-∞` give `0`, `+∞` gives `n`.

Fast path without `Int` or the model: `NaN` or `x < 1` gives `0`; for `1 ≤ x < 2⁶³` the truncation
`toUInt64` is the floor; beyond that `floorInt` is exact (and `+∞`, not finite, gives `n`).

It takes the format primitives as arguments, and not `[ROps F]` or `[IEEEBinary F]`: the `ROps`
instances of `Float64` and `Float32` set their field `cellIndex` from it, and `IEEEBinary F`
requires `ROps F`. The comparisons are the order instances that core gives the float types. The
field `IEEEBinary.cellIndex_def` says that `ROps.cellIndex` is this body, and holds by `rfl`. -/
@[inline] def cellIndex {F : Type} [LE F] [LT F] [OfNat F 1] [DecidableLE F] [DecidableLT F]
    (toUInt64 : F → UInt64) (isFinite : F → Bool) (floorInt : F → Int) (two63 : F)
    (x : F) (n : Nat) : Fin (n + 1) :=
  if 1 ≤ x then
    if x < two63 then ⟨min (toUInt64 x).toNat n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    else if isFinite x then ⟨min (floorInt x).toNat n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    else ⟨n, Nat.lt_succ_self n⟩
  else ⟨0, Nat.succ_pos n⟩

end NumLean.IEEEBinary
