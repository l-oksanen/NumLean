module

public import NumLean.Data.Scalars.DoubleDouble
public import NumLean.Data.Scalars.IEEE.OfBits
public import NumLean.Data.Scalars.Float64.Rounding
public import NumLean.Data.Scalars.Float32.Rounding
public meta import NumLean.Data.Scalars.DoubleDouble
public meta import NumLean.Data.Scalars.IEEE.OfBits
public meta import NumLean.Data.Scalars.Float64.Rounding
public meta import NumLean.Data.Scalars.Float32.Rounding

/-!
# Tests of `NumLean.Data.Scalars.DoubleDouble.Basic`

`ofF` keeps the value, and `normalize` of a pair with `|lo| ≤ |hi|` keeps the exact value
(`normalize_spec`) and returns a normalized pair: `hi + lo = hi` computed in `F` (so `hi` is a
nearest float of `hi + lo`) and `|lo| ≤ u |hi|`. Checked on `Float` and `Float32` in exact
rational arithmetic, read off the bits (`ofBits64`, `ofBits32`), on pseudo-random pairs.
-/

@[expose] public section

namespace NumLean.Tests.DoubleDouble

open NumLean

def ratAbs (x : Rat) : Rat := if x < 0 then -x else x

def val64 (x : DoubleDouble Float) : Rat := ofBits64 x.hi.toBits + ofBits64 x.lo.toBits
def val32 (x : DoubleDouble Float32) : Rat := ofBits32 x.hi.toBits + ofBits32 x.lo.toBits

def normalized64 (x : DoubleDouble Float) : Bool :=
  x.hi + x.lo == x.hi && ratAbs (ofBits64 x.lo.toBits) * 2 ^ 53 ≤ ratAbs (ofBits64 x.hi.toBits)
def normalized32 (x : DoubleDouble Float32) : Bool :=
  x.hi + x.lo == x.hi && ratAbs (ofBits32 x.lo.toBits) * 2 ^ 24 ≤ ratAbs (ofBits32 x.hi.toBits)

/-- A pseudo-random bit pattern (a mixed LCG). -/
def sample (i : Nat) : UInt64 :=
  let s := (i.toUInt64 + 1) * 6364136223846793005 + 1442695040888963407
  let s := (s ^^^ (s >>> 29)) * 0xBF58476D1CE4E5B9
  s ^^^ (s >>> 32)

def withExp64 (x base r sh : UInt64) : Float :=
  Float.ofBits ((x &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| ((base + (r >>> sh)) <<< 52))

def withExp32 (x base r sh : UInt32) : Float32 :=
  Float32.ofBits ((x &&& (0x807FFFFF : UInt32)) ||| ((base + (r >>> sh)) <<< 23))

/-- Pairs with exponents within 32 of each other; the larger in absolute value goes to `hi`. -/
def pair64 (i : Nat) : DoubleDouble Float :=
  let b := sample (2 * i)
  let b' := sample (2 * i + 1)
  let x := withExp64 b 1007 b 59
  let y := withExp64 b' 1007 b' 59
  if ratAbs (ofBits64 y.toBits) ≤ ratAbs (ofBits64 x.toBits) then ⟨x, y⟩ else ⟨y, x⟩

def pair32 (i : Nat) : DoubleDouble Float32 :=
  let b := (sample (2 * i) >>> 11).toUInt32
  let b' := (sample (2 * i + 1) >>> 11).toUInt32
  let x := withExp32 b 115 b 28
  let y := withExp32 b' 115 b' 28
  if ratAbs (ofBits32 y.toBits) ≤ ratAbs (ofBits32 x.toBits) then ⟨x, y⟩ else ⟨y, x⟩

def allOk (n : Nat) (f : Nat → Bool) : Bool := Id.run do
  for i in [0:n] do
    unless f i do return false
  return true

#guard allOk 6000 fun i => let a := withExp64 (sample i) 1007 (sample i) 59
  val64 (DoubleDouble.ofF a) == ofBits64 a.toBits && normalized64 (DoubleDouble.ofF a)
#guard allOk 6000 fun i => let a := withExp32 (sample i).toUInt32 115 (sample i).toUInt32 28
  val32 (DoubleDouble.ofF a) == ofBits32 a.toBits && normalized32 (DoubleDouble.ofF a)

#guard allOk 6000 fun i => let x := pair64 i
  val64 x.normalize == val64 x && normalized64 x.normalize
#guard allOk 6000 fun i => let x := pair32 i
  val32 x.normalize == val32 x && normalized32 x.normalize

end NumLean.Tests.DoubleDouble
