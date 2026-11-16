module

public import Init.Data.Float.Float32
public import NumLean.Scalar.Internal.FastLiterals
public import NumLean.Scalar.Internal.Float32.Basic
public import NumLean.Scalar.Internal.FloatModel

/-!
# Exact `floor`/`ceil`/`round` on `Float32`

`exactFloor`/`exactCeil`/`exactRound` on `Float32` are the model functions of
`NumLean/Scalar/Internal/FloatModel.lean` in `Format.binary32` (their exactness is proved in
`NumLean/Rounding/Internal/IEEE/Model/Floor.lean`), each a one-line use of `IEEEBinary.ofUnpacked₁`
(same file) with `Float32.unpack`/`pack` (`Float32/Basic.lean`). The compiled code is C `floorf`/`ceilf`/`roundf`; as for `Float64`, a
bit-manipulation path on `toBits : UInt32` that could be proved equal to the body is slower
(`Benchmarks/FloorBenchmark.lean`), so the C call stays. `Tests/Scalar/ExactFloor.lean` pins the logical
bodies to the C bits in the kernel and compares the compiled path and the model at run time.
-/

@[expose] public section

namespace NumLean.Float32

/-- `⌊x⌋` as a `Float32`, exactly (IEEE `floor`): the model function `floorToIntegral`.

Trusted run-time code: the compiled code is C `floorf`, which is exact, so it agrees with the body
bit for bit, signed zeros included (`floor 0.3 = +0`, `floor (-0) = -0`). NaN payloads are
identified by core's model. -/
@[implemented_by _root_.Float32.floor]
def exactFloor (x : _root_.Float32) : _root_.Float32 :=
  IEEEBinary.ofUnpacked₁ unpack pack (Float.Model.UnpackedFloat.floorToIntegral .binary32) x

/-- `⌈x⌉` as a `Float32`, exactly (IEEE `ceil`): the model function `ceilToIntegral`.

Trusted run-time code: the compiled code is C `ceilf`, exact, equal to the body bit for bit
(`ceil (-0.3) = -0`). NaN payloads are identified by core's model. -/
@[implemented_by _root_.Float32.ceil]
def exactCeil (x : _root_.Float32) : _root_.Float32 :=
  IEEEBinary.ofUnpacked₁ unpack pack (Float.Model.UnpackedFloat.ceilToIntegral .binary32) x

/-- The nearest integer to `x` as a `Float32`, ties away from zero (IEEE
`roundToIntegralTiesToAway`): the model function `roundToIntegral`.

Trusted run-time code: the compiled code is C `roundf`, exact, equal to the body bit for bit
(`round (-0.3) = -0`). NaN payloads are identified by core's model. -/
@[implemented_by _root_.Float32.round]
def exactRound (x : _root_.Float32) : _root_.Float32 :=
  IEEEBinary.ofUnpacked₁ unpack pack (Float.Model.UnpackedFloat.roundToIntegral .binary32) x

/-- The exact integer `⌊x⌋`, with no saturation; `0` for `NaN` and `±∞`. Model code, off the hot
path (see `ROps.cellIndex` for the fast clamped version). -/
def floorInt (x : _root_.Float32) : Int :=
  IEEEBinary.ofUnpacked₁ unpack id Float.Model.UnpackedFloat.floorInt x

/-- `2⁶³` as a bit pattern, so that no software literal conversion runs at run time. -/
def two63 : _root_.Float32 := _root_.Float32.ofBits 0x5F000000

end NumLean.Float32
