/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Float64
public import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Float64
public meta import NumLean.Scalar.Float32

/-!
# Tests of core's `Float.fma` and `Float32.fma`

`Float.fma` and `Float32.fma` have the model function `Float.Model.UnpackedFloat.fma` as their logical body and C
`fma`/`fmaf` as their compiled code. Three kinds of test:

* the logical bodies are checked in the kernel against the bits of C `fma`/`fmaf` (`table64`,
  `table32`, generated with the C library): exact ties (round to even), a tie broken by the odd
  neighbour, cancellation, products and sums in the subnormal range, results that underflow to
  `±0`, overflow (also overflow of the product alone that the fused sum avoids), signed zeros,
  `∞ * 0`, `∞ - ∞`, `NaN`. A `NaN` result is stored as the model's canonical `NaN` (the sign of the
  default `NaN` of the C library is platform specific) and compared as "both `NaN`";
* the compiled code gives the same bits on the tables (`#guard`), and the model body and the
  compiled code agree on every row of the tables (`tableAgrees64`, `tableAgrees32`);
* the model bodies agree with the compiled code on pseudo-random samples at run time: normal
  operands, an addend that nearly cancels the product, and operands near the underflow threshold.
-/

@[expose] public section

namespace NumLean.Tests.Fma

open NumLean

/-! ### Expected results

Each row is `(a, b, c, ROps.fma a b c)` as bit patterns, computed with C. -/

def table64 : List (UInt64 × UInt64 × UInt64 × UInt64) := [
  -- tie 1 + 2^-53 rounds to even (1)
  (0x3FF0000000000000, 0x3FF0000000000000, 0x3CA0000000000000, 0x3FF0000000000000),
  -- just above the tie rounds up
  (0x3FF0000000000000, 0x3FF0000000000000, 0x3CA0000000000001, 0x3FF0000000000001),
  -- tie, odd neighbour: rounds up to even
  (0x3FF0000000000000, 0x3FF0000000000001, 0x3CA0000000000000, 0x3FF0000000000002),
  -- 1 - 2^-53 exactly representable
  (0x3FF0000000000000, 0x3FF0000000000000, 0xBCA0000000000000, 0x3FEFFFFFFFFFFFFF),
  -- 1 - 2^-54: tie between 1 - 2^-53 and 1 (even: 1)
  (0x3FF0000000000000, 0x3FF0000000000000, 0xBC90000000000000, 0x3FF0000000000000),
  -- cancellation (1+2^-52)^2 - 1
  (0x3FF0000000000001, 0x3FF0000000000001, 0xBFF0000000000000, 0x3CC0000000000000),
  -- (1+2^-27)(1-2^-27) - 1 = -2^-54 exactly
  (0x3FF0000002000000, 0x3FEFFFFFFC000000, 0xBFF0000000000000, 0xBC90000000000000),
  -- product error of 3 * fl(1/3)
  (0x4008000000000000, 0x3FD5555555555555, 0xBFF0000000000000, 0xBC90000000000000),
  -- 0.1 * 0.1 - 0.01
  (0x3FB999999999999A, 0x3FB999999999999A, 0xBF847AE147AE147B, 0x3C30A3D70A3D70A4),
  -- 0.1 * 10 - 1
  (0x3FB999999999999A, 0x4024000000000000, 0xBFF0000000000000, 0x3C90000000000000),
  -- subnormal tie 2^-1075 rounds to 0
  (0x0000000000000001, 0x3FE0000000000000, 0x0000000000000000, 0x0000000000000000),
  -- subnormal 0.75 * 2^-1074 rounds to 2^-1074
  (0x0000000000000001, 0x3FE8000000000000, 0x0000000000000000, 0x0000000000000001),
  -- subnormal tie 1.5 * 2^-1074 rounds to 2 * 2^-1074
  (0x0000000000000001, 0x3FF8000000000000, 0x0000000000000000, 0x0000000000000002),
  -- negative tie
  (0x0000000000000001, 0xBFE0000000000000, 0x0000000000000000, 0x8000000000000000),
  -- 2^-1080 underflows to +0
  (0x1E30000000000000, 0x1E30000000000000, 0x0000000000000000, 0x0000000000000000),
  -- 2^-1070 subnormal exact
  (0x1E30000000000000, 0x1ED0000000000000, 0x0000000000000000, 0x0000000000000010),
  -- subnormal-range product 2^-1022 (1 - 2^-53)
  (0x0010000000000000, 0x3FEFFFFFFFFFFFFF, 0x0000000000000000, 0x0010000000000000),
  -- cancellation into the subnormals
  (0x0010000000000000, 0x3FF0000000000001, 0x8010000000000000, 0x0000000000000001),
  -- tiny product plus the least subnormal
  (0x1A70000000000000, 0x1A70000000000000, 0x0000000000000001, 0x0000000000000001),
  -- overflow to +inf
  (0x7FEFFFFFFFFFFFFF, 0x4000000000000000, 0x0000000000000000, 0x7FF0000000000000),
  -- DBL_MAX * 2 - DBL_MAX = DBL_MAX, no overflow
  (0x7FEFFFFFFFFFFFFF, 0x4000000000000000, 0xFFEFFFFFFFFFFFFF, 0x7FEFFFFFFFFFFFFF),
  -- DBL_MAX + DBL_MAX overflows
  (0x7FEFFFFFFFFFFFFF, 0x3FF0000000000000, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000),
  -- overflow just above DBL_MAX
  (0x7FEFFFFFFFFFFFFF, 0x3FF0000000000001, 0x0000000000000000, 0x7FF0000000000000),
  -- DBL_MAX + half ulp: tie rounds to even (overflow)
  (0x7FEFFFFFFFFFFFFF, 0x3FF0000000000000, 0x7C90000000000000, 0x7FF0000000000000),
  -- -DBL_MAX * 2 + DBL_MAX = -DBL_MAX
  (0xFFEFFFFFFFFFFFFF, 0x4000000000000000, 0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF),
  -- +0 * 5 + -0 = +0
  (0x0000000000000000, 0x4014000000000000, 0x8000000000000000, 0x0000000000000000),
  -- -0 * 5 + -0 = -0
  (0x8000000000000000, 0x4014000000000000, 0x8000000000000000, 0x8000000000000000),
  -- -0 * 5 + +0 = +0
  (0x8000000000000000, 0x4014000000000000, 0x0000000000000000, 0x0000000000000000),
  -- exact cancellation gives +0
  (0x3FF0000000000000, 0xBFF0000000000000, 0x3FF0000000000000, 0x0000000000000000),
  -- exact cancellation gives +0 (second)
  (0xBFF0000000000000, 0xBFF0000000000000, 0xBFF0000000000000, 0x0000000000000000),
  -- 0.25 exactly
  (0x3FE0000000000000, 0x3FE0000000000000, 0x0000000000000000, 0x3FD0000000000000),
  -- 1.5 DBL_MAX - DBL_MAX: the product alone overflows, the fused sum is 0.5 DBL_MAX
  (0x7FE7FFFFFFFFFFFF, 0x4000000000000000, 0xFFEFFFFFFFFFFFFF, 0x7FDFFFFFFFFFFFFE),
  -- overflowing product plus a huge negative addend: -1e308 + 1e400 -> +inf
  (0x6974E718D7D7625A, 0x6974E718D7D7625A, 0xFFE1CCF385EBC8A0, 0x7FF0000000000000),
  -- inf * 0 + 1 = NaN
  (0x7FF0000000000000, 0x0000000000000000, 0x3FF0000000000000, 0x7FF8000000000000),
  -- inf - inf = NaN
  (0x7FF0000000000000, 0x4000000000000000, 0xFFF0000000000000, 0x7FF8000000000000),
  -- inf
  (0x7FF0000000000000, 0x4000000000000000, 0x3FF0000000000000, 0x7FF0000000000000),
  -- -inf
  (0x4000000000000000, 0xFFF0000000000000, 0x3FF0000000000000, 0xFFF0000000000000),
  -- inf
  (0x3FF0000000000000, 0x4000000000000000, 0x7FF0000000000000, 0x7FF0000000000000),
  -- NaN
  (0x7FF8000000000000, 0x3FF0000000000000, 0x3FF0000000000000, 0x7FF8000000000000),
  -- NaN (addend)
  (0x3FF0000000000000, 0x3FF0000000000000, 0x7FF8000000000000, 0x7FF8000000000000),
  -- large exponent gap
  (0x4340000000000001, 0x4008000000000000, 0xC340000000000001, 0x4350000000000001),
  -- tiny addend below half ulp
  (0x3FF0000000000000, 0x0000000000000001, 0x3FF0000000000000, 0x3FF0000000000000),
  -- exponent gap 2000
  (0x7E70000000000000, 0x0170000000000000, 0x0000000000000001, 0x3FF0000000000000),
]

def table32 : List (UInt32 × UInt32 × UInt32 × UInt32) := [
  -- tie 1 + 2^-24 rounds to even (1)
  (0x3F800000, 0x3F800000, 0x33800000, 0x3F800000),
  -- just above the tie rounds up
  (0x3F800000, 0x3F800000, 0x33800001, 0x3F800001),
  -- tie, odd neighbour: rounds up to even
  (0x3F800000, 0x3F800001, 0x33800000, 0x3F800002),
  -- 1 - 2^-25: tie between 1 - 2^-24 and 1
  (0x3F800000, 0x3F800000, 0xB3000000, 0x3F800000),
  -- cancellation (1+2^-23)^2 - 1
  (0x3F800001, 0x3F800001, 0xBF800000, 0x34800000),
  -- (1+2^-12)(1-2^-12) - 1 = -2^-24 exactly
  (0x3F800800, 0x3F7FF000, 0xBF800000, 0xB3800000),
  -- product error of 3 * fl(1/3)
  (0x40400000, 0x3EAAAAAB, 0xBF800000, 0x33000000),
  -- 0.1 * 0.1 - 0.01
  (0x3DCCCCCD, 0x3DCCCCCD, 0xBC23D70A, 0x300F5C29),
  -- subnormal tie 2^-150 rounds to 0
  (0x00000001, 0x3F000000, 0x00000000, 0x00000000),
  -- subnormal 0.75 * 2^-149 rounds to 2^-149
  (0x00000001, 0x3F400000, 0x00000000, 0x00000001),
  -- subnormal tie 1.5 * 2^-149 rounds to 2 * 2^-149
  (0x00000001, 0x3FC00000, 0x00000000, 0x00000002),
  -- negative tie
  (0x00000001, 0xBF000000, 0x00000000, 0x80000000),
  -- 2^-160 underflows to +0
  (0x17800000, 0x17800000, 0x00000000, 0x00000000),
  -- subnormal-range product
  (0x00800000, 0x3F7FFFFF, 0x00000000, 0x00800000),
  -- cancellation into the subnormals
  (0x00800000, 0x3F800001, 0x80800000, 0x00000001),
  -- overflow to +inf
  (0x7F7FFFFF, 0x40000000, 0x00000000, 0x7F800000),
  -- FLT_MAX * 2 - FLT_MAX = FLT_MAX, no overflow
  (0x7F7FFFFF, 0x40000000, 0xFF7FFFFF, 0x7F7FFFFF),
  -- FLT_MAX + FLT_MAX overflows
  (0x7F7FFFFF, 0x3F800000, 0x7F7FFFFF, 0x7F800000),
  -- FLT_MAX + half ulp: tie to even (overflow)
  (0x7F7FFFFF, 0x3F800000, 0x73000000, 0x7F800000),
  -- +0 * 5 + -0 = +0
  (0x00000000, 0x40A00000, 0x80000000, 0x00000000),
  -- -0 * 5 + -0 = -0
  (0x80000000, 0x40A00000, 0x80000000, 0x80000000),
  -- exact cancellation gives +0
  (0x3F800000, 0xBF800000, 0x3F800000, 0x00000000),
  -- inf * 0 + 1 = NaN
  (0x7F800000, 0x00000000, 0x3F800000, 0x7FC00000),
  -- inf - inf = NaN
  (0x7F800000, 0x40000000, 0xFF800000, 0x7FC00000),
  -- inf
  (0x7F800000, 0x40000000, 0x3F800000, 0x7F800000),
  -- NaN
  (0x7FC00000, 0x3F800000, 0x3F800000, 0x7FC00000),
  -- exponent gap 200
  (0x71800000, 0x0D800000, 0x00000001, 0x3F800000),
]


/-- Equal bits, or both `NaN` (the model does not keep payloads or signs of a `NaN`). -/
def sameF64 (a b : Float) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)
def sameF32 (a b : Float32) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)

/-- One row of `table64` holds for `fma`. -/
def row64 (r : UInt64 × UInt64 × UInt64 × UInt64) : Bool :=
  sameF64 (Float.fma (Float.ofBits r.1) (Float.ofBits r.2.1) (Float.ofBits r.2.2.1))
    (Float.ofBits r.2.2.2)

/-- One row of `table32` holds for `fma`. -/
def row32 (r : UInt32 × UInt32 × UInt32 × UInt32) : Bool :=
  sameF32 (Float32.fma (Float32.ofBits r.1) (Float32.ofBits r.2.1) (Float32.ofBits r.2.2.1))
    (Float32.ofBits r.2.2.2)

/-! ### Kernel-checked values of the logical bodies -/

theorem table64_ok : table64.all row64 = true := by decide +kernel

theorem table32_ok : table32.all row32 = true := by decide +kernel

/-! ### The compiled path -/

#guard table64.all row64

#guard table32.all row32

/-- The model bodies, spelled out: `fma` is compiled to C, these are not. -/
def modelFma64 (a b c : Float) : Float :=
  Float.ofModel (Float.Model.pack (.fma .binary64 a.toModel.unpack b.toModel.unpack
    c.toModel.unpack))

def modelFma32 (a b c : Float32) : Float32 :=
  Float32.ofModel (Float32.Model.pack (.fma .binary32 a.toModel.unpack b.toModel.unpack
    c.toModel.unpack))

/-- The compiled `fma` and the model body agree on every operand triple of `table64`
(whatever the expected column says). -/
def tableAgrees64 : Bool :=
  table64.all fun r =>
    sameF64 (modelFma64 (Float.ofBits r.1) (Float.ofBits r.2.1) (Float.ofBits r.2.2.1))
      (Float.fma (Float.ofBits r.1) (Float.ofBits r.2.1) (Float.ofBits r.2.2.1))

def tableAgrees32 : Bool :=
  table32.all fun r =>
    sameF32 (modelFma32 (Float32.ofBits r.1) (Float32.ofBits r.2.1) (Float32.ofBits r.2.2.1))
      (Float32.fma (Float32.ofBits r.1) (Float32.ofBits r.2.1) (Float32.ofBits r.2.2.1))

#guard tableAgrees64

#guard tableAgrees32

/-- A pseudo-random bit pattern (a mixed LCG). -/
def sample (i : Nat) : UInt64 :=
  let s := (i.toUInt64 + 1) * 6364136223846793005 + 1442695040888963407
  let s := (s ^^^ (s >>> 29)) * 0xBF58476D1CE4E5B9
  s ^^^ (s >>> 32)

/-- `x` with its biased exponent replaced by `base + (r >>> sh)`. -/
def withExp64 (x base r sh : UInt64) : Float :=
  Float.ofBits ((x &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| ((base + (r >>> sh)) <<< 52))

/-- The three families of operands of `Float`, with `b`, `b'`, `b''` pseudo-random bits: exponents
within 32 of `0`; `c` close to `-(a * b)` with its last bits flipped (cancellation); exponents near
`-540`, where products reach the subnormals. -/
def operands64 (i : Nat) : Float × Float × Float :=
  let b := sample (3 * i)
  let b' := sample (3 * i + 1)
  let b'' := sample (3 * i + 2)
  match i % 3 with
  | 0 => (withExp64 b 1007 b 59, withExp64 b' 1007 b' 59, withExp64 b'' 975 b'' 58)
  | 1 =>
    let x := withExp64 b 1011 b 60
    let y := withExp64 b' 1011 b' 60
    (x, y, Float.ofBits ((-(x * y)).toBits ^^^ (b'' >>> 40)))
  | _ => (withExp64 b 483 b 58, withExp64 b' 483 b' 58, withExp64 b'' 1 b'' 54)

/-- `x` with its biased exponent replaced by `base + (r >>> sh)`. -/
def withExp32 (x base r sh : UInt32) : Float32 :=
  Float32.ofBits ((x &&& (0x807FFFFF : UInt32)) ||| ((base + (r >>> sh)) <<< 23))

/-- As `operands64` for `Float32`. -/
def operands32 (i : Nat) : Float32 × Float32 × Float32 :=
  let b := (sample (3 * i) >>> 11).toUInt32
  let b' := (sample (3 * i + 1) >>> 11).toUInt32
  let b'' := (sample (3 * i + 2) >>> 11).toUInt32
  match i % 3 with
  | 0 => (withExp32 b 115 b 28, withExp32 b' 115 b' 28, withExp32 b'' 103 b'' 27)
  | 1 =>
    let x := withExp32 b 121 b 29
    let y := withExp32 b' 121 b' 29
    (x, y, Float32.ofBits ((-(x * y)).toBits ^^^ (b'' >>> 20)))
  | _ => (withExp32 b 55 b 27, withExp32 b' 55 b' 27, withExp32 b'' 1 b'' 25)

/-- The model body equals the compiled `fma` on `n` pseudo-random operand triples. -/
def modelAgrees64 (n : Nat) : Bool := Id.run do
  for i in [0:n] do
    let (a, b, c) := operands64 i
    unless sameF64 (modelFma64 a b c) (Float.fma a b c) do
      return false
  return true

def modelAgrees32 (n : Nat) : Bool := Id.run do
  for i in [0:n] do
    let (a, b, c) := operands32 i
    unless sameF32 (modelFma32 a b c) (Float32.fma a b c) do
      return false
  return true

#guard modelAgrees64 20000

#guard modelAgrees32 20000

end NumLean.Tests.Fma
