module

public import Init.Data.Float.Float
public import Init.Data.Float.Model.Float
public import Init.Data.Float.Model.Unpacked.Round
public import NumLean.Data.Scalars.Float64.Basic
public import NumLean.Data.Scalars.IEEE.Floor

/-!
# Exact `floor`/`ceil`/`round` on `Float`

The model functions `UnpackedFloat.floorToIntegral`/`ceilToIntegral`/`roundToIntegral` and
`floorInt`/`ceilInt`/`roundInt` are in `NumLean/Data/Scalars/IEEE/Floor.lean`, which this file
imports.

* `NumLean.Float.exactFloor`, `exactCeil`, `exactRound`: logical body is the model function; the
  compiled code is C `floor`/`ceil`/`round`. This is trusted run-time code: IEEE `floor`/`ceil`/
  `round` are exact, so the C result is the model's bit for bit, signed zeros included
  (`floor 0.3 = +0`, `ceil (-0.3) = -0`, `round (-0.3) = -0`). NaN payloads are identified by the
  model. The C call stays because a bit-manipulation path on `toBits`, which could be proved equal
  to the body, is slower (`Benchmarks/FloorBenchmark.lean`, rule 7 of the rounding plan).
* `NumLean.Float.floorInt`: the exact `⌊x⌋ : Int` without saturation; `0` for NaN and `±∞`. Model
  code, off the hot path.
* `NumLean.Float.cellIndex`: `⌊x⌋` clamped to `[0, n]`, with a fast path without `Int`.
-/

@[expose] public section

namespace NumLean.Float

/-- `⌊x⌋` as a `Float`, exactly (IEEE `floor`): the model function `floorToIntegral`.

Trusted run-time code: the compiled code is C `floor`, which is exact, so it agrees with the body
bit for bit, signed zeros included (`floor 0.3 = +0`, `floor (-0) = -0`). NaN payloads are
identified by core's model. -/
@[implemented_by _root_.Float.floor]
def exactFloor (x : _root_.Float) : _root_.Float :=
  _root_.Float.ofModel
    (_root_.Float.Model.pack (_root_.Float.Model.UnpackedFloat.floorToIntegral .binary64
      x.toModel.unpack))

/-- `⌈x⌉` as a `Float`, exactly (IEEE `ceil`): the model function `ceilToIntegral`.

Trusted run-time code: the compiled code is C `ceil`, exact, equal to the body bit for bit
(`ceil (-0.3) = -0`). NaN payloads are identified by core's model. -/
@[implemented_by _root_.Float.ceil]
def exactCeil (x : _root_.Float) : _root_.Float :=
  _root_.Float.ofModel
    (_root_.Float.Model.pack (_root_.Float.Model.UnpackedFloat.ceilToIntegral .binary64
      x.toModel.unpack))

/-- The nearest integer to `x` as a `Float`, ties away from zero (IEEE `roundToIntegralTiesToAway`):
the model function `roundToIntegral`.

Trusted run-time code: the compiled code is C `round`, exact, equal to the body bit for bit
(`round (-0.3) = -0`). NaN payloads are identified by core's model. -/
@[implemented_by _root_.Float.round]
def exactRound (x : _root_.Float) : _root_.Float :=
  _root_.Float.ofModel
    (_root_.Float.Model.pack (_root_.Float.Model.UnpackedFloat.roundToIntegral .binary64
      x.toModel.unpack))

/-- The exact integer `⌊x⌋`, with no saturation; `0` for `NaN` and `±∞`. Model code, off the hot
path (see `cellIndex` for the fast clamped version). -/
def floorInt (x : _root_.Float) : Int := x.toModel.unpack.floorInt

/-- `2⁶³` as a bit pattern: a decimal literal `≥ 2⁵³` goes through the slow software path at run
time. -/
def two63 : _root_.Float := _root_.Float.ofBits 0x43E0000000000000

/-- The cell index `⌊x⌋` clamped to `[0, n]`: `NaN` and `-∞` give `0`, `+∞` gives `n`.

Fast path without `Int` or the model: `NaN` or `x < 1` gives `0`; for `1 ≤ x < 2⁶³` truncation to
`UInt64` is the floor; beyond that `floorInt` is exact (and `+∞` gives `n`). -/
def cellIndex (x : _root_.Float) (n : Nat) : Fin (n + 1) :=
  if 1 ≤ x then
    if x < two63 then ⟨min x.toUInt64.toNat n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    else if x.isFinite then ⟨min (floorInt x).toNat n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    else ⟨n, Nat.lt_succ_self n⟩
  else ⟨0, Nat.succ_pos n⟩

end NumLean.Float
