module

public import Init.Data.Float.Float32
public import NumLean.Data.Scalars.FastLiterals
public import NumLean.Data.Scalars.Float32.Basic
public import NumLean.Data.Scalars.IEEE.Floor
public import NumLean.Data.Scalars.IEEE.OfUnpacked

/-!
# Exact `floor`/`ceil`/`round` on `Float32`

`exactFloor`/`exactCeil`/`exactRound` on `Float32` are the model functions of
`NumLean/Data/Scalars/IEEE/Floor.lean` in `Format.binary32`, each a one-line use of `IEEEBinary.ofUnpacked₁`
(`IEEE/OfUnpacked.lean`) with `Float32.unpack`/`pack` (`Float32/Basic.lean`). The compiled code is C `floorf`/`ceilf`/`roundf`; as for `Float64`, a
bit-manipulation path on `toBits : UInt32` that could be proved equal to the body is slower
(`Benchmarks/FloorBenchmark.lean`, rule 7 of the rounding plan), so the C call stays.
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
path (see `cellIndex` for the fast clamped version). -/
def floorInt (x : _root_.Float32) : Int :=
  IEEEBinary.ofUnpacked₁ unpack id Float.Model.UnpackedFloat.floorInt x

/-- `2⁶³` as a bit pattern, so that no software literal conversion runs at run time. -/
def two63 : _root_.Float32 := _root_.Float32.ofBits 0x5F000000

/-- The cell index `⌊x⌋` clamped to `[0, n]`: `NaN` and `-∞` give `0`, `+∞` gives `n`.

Fast path without `Int` or the model: `NaN` or `x < 1` gives `0`; for `1 ≤ x < 2⁶³` truncation to
`UInt64` is the floor; beyond that `floorInt` is exact (and `+∞` gives `n`). -/
def cellIndex (x : _root_.Float32) (n : Nat) : Fin (n + 1) :=
  if 1 ≤ x then
    if x < two63 then ⟨min x.toUInt64.toNat n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    else if x.isFinite then ⟨min (floorInt x).toNat n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    else ⟨n, Nat.lt_succ_self n⟩
  else ⟨0, Nat.succ_pos n⟩

end NumLean.Float32
