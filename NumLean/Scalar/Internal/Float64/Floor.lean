module

public import Init.Data.Float.Float
public import Init.Data.Float.Model.Float
public import Init.Data.Float.Model.Unpacked.Round
public import NumLean.Scalar.Internal.Float64.Basic
public import NumLean.Scalar.Internal.FloatModel

/-!
# Exact `floor`/`ceil`/`round` on `Float64`

The model functions `UnpackedFloat.floorToIntegral`/`ceilToIntegral`/`roundToIntegral` and
`floorInt`/`ceilInt`/`roundInt` are defined in `NumLean/Scalar/Internal/FloatModel.lean`, which
this file imports; their exactness is proved in `NumLean/Rounding/Internal/IEEE/Model/Floor.lean`. Each
definition here is a one-line use of `IEEEBinary.ofUnpacked₁` (same file) with `Float64.unpack`/`pack` (`Float64/Basic.lean`).

* `NumLean.Float64.exactFloor`, `exactCeil`, `exactRound`: logical body is the model function; the
  compiled code is C `floor`/`ceil`/`round`. This is trusted run-time code: IEEE `floor`/`ceil`/
  `round` are exact, so the C result is the model's bit for bit, signed zeros included
  (`floor 0.3 = +0`, `ceil (-0.3) = -0`, `round (-0.3) = -0`). NaN payloads are identified by the
  model. The C call stays because a bit-manipulation path on `toBits`, which could be proved equal
  to the body, is slower (`Benchmarks/FloorBenchmark.lean`). `Tests/Scalar/ExactFloor.lean` pins the logical
  bodies to the C bits in the kernel and compares the compiled path and the model at run time.
* `NumLean.Float64.floorInt`: the exact `⌊x⌋ : Int` without saturation; `0` for NaN and `±∞`. Model
  code, off the hot path.
* `NumLean.Float64.two63`: `2⁶³`, the bound of the fast path of `ROps.cellIndex` (the generic body
  is `IEEEBinary.cellIndex`, `Scalar/Internal/FloatModel.lean`, which `Float64/Algebra.lean` instantiates).
-/

@[expose] public section

namespace NumLean.Float64

/-- C `floor`, `ceil`, `round` at `Float64`: `implemented_by` compares types syntactically, so core's
functions on `Float` are restated at `Float64`; the wrappers are inlined. -/
@[inline] private def floorNative (x : Float64) : Float64 := Float.floor x
@[inline] private def ceilNative (x : Float64) : Float64 := Float.ceil x
@[inline] private def roundNative (x : Float64) : Float64 := Float.round x

/-- `⌊x⌋` as a `Float64`, exactly (IEEE `floor`): the model function `floorToIntegral`.

Trusted run-time code: the compiled code is C `floor`, which is exact, so it agrees with the body
bit for bit, signed zeros included (`floor 0.3 = +0`, `floor (-0) = -0`). NaN payloads are
identified by core's model. -/
@[implemented_by floorNative]
def exactFloor (x : Float64) : Float64 :=
  IEEEBinary.ofUnpacked₁ unpack pack (Float.Model.UnpackedFloat.floorToIntegral .binary64) x

/-- `⌈x⌉` as a `Float64`, exactly (IEEE `ceil`): the model function `ceilToIntegral`.

Trusted run-time code: the compiled code is C `ceil`, exact, equal to the body bit for bit
(`ceil (-0.3) = -0`). NaN payloads are identified by core's model. -/
@[implemented_by ceilNative]
def exactCeil (x : Float64) : Float64 :=
  IEEEBinary.ofUnpacked₁ unpack pack (Float.Model.UnpackedFloat.ceilToIntegral .binary64) x

/-- The nearest integer to `x` as a `Float64`, ties away from zero (IEEE `roundToIntegralTiesToAway`):
the model function `roundToIntegral`.

Trusted run-time code: the compiled code is C `round`, exact, equal to the body bit for bit
(`round (-0.3) = -0`). NaN payloads are identified by core's model. -/
@[implemented_by roundNative]
def exactRound (x : Float64) : Float64 :=
  IEEEBinary.ofUnpacked₁ unpack pack (Float.Model.UnpackedFloat.roundToIntegral .binary64) x

/-- The exact integer `⌊x⌋`, with no saturation; `0` for `NaN` and `±∞`. Model code, off the hot
path (see `ROps.cellIndex` for the fast clamped version). -/
def floorInt (x : Float64) : Int :=
  IEEEBinary.ofUnpacked₁ unpack id Float.Model.UnpackedFloat.floorInt x

/-- `2⁶³` as a bit pattern: a decimal literal `≥ 2⁵³` goes through the slow software path at run
time. -/
def two63 : Float64 := Float.ofBits 0x43E0000000000000

end NumLean.Float64
