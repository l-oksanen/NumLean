module

public import NumLean.Rounding.Internal.IEEE.ErrorFree
public import NumLean.Rounding.Internal.IEEE.OfBits
public import NumLean.Data.Scalars.Float64.Rounding
public import NumLean.Data.Scalars.Float32.Rounding
public meta import NumLean.Rounding.Internal.IEEE.ErrorFree
public meta import NumLean.Rounding.Internal.IEEE.OfBits
public meta import NumLean.Data.Scalars.Float64.Rounding
public meta import NumLean.Data.Scalars.Float32.Rounding

/-!
# Tests of `NumLean.Data.Scalars.IEEE.ErrorFree`

`fastTwoSum`, `twoSum` and `twoProd` return a pair whose exact value is that of the exact sum
(product): `toReal_spec` proves it for all finite operands that satisfy the hypotheses of
`fastTwoSum_spec`, `twoSum_spec`, `twoProd_spec`. These tests check it at run time on `Float` and
`Float32` in exact rational arithmetic, read off the bits: ties, cancellation, subnormal
operands and results, operands of very different sizes, and pseudo-random samples; and check
`|t| ≤ u |s|`.
-/

@[expose] public section

namespace NumLean.Tests.IEEEErrorFree

open NumLean

/-! ### Exact values of floats, read off the bits -/

/-- `m · 2^e` as a rational. -/
def mulPow2 (m : Nat) (e : Int) : Rat :=
  if 0 ≤ e then (m * 2 ^ e.toNat : Nat) else Rat.divInt m ((2 : Int) ^ (-e).toNat)

/-- The exact value of a `Float`, from its sign, exponent and mantissa fields. `NaN` and `∞` read
as `0` (the tests do not produce them). -/
def ratOf64 (x : Float) : Rat :=
  let b := x.toBits
  let ex := ((b >>> 52) &&& 0x7FF).toNat
  let m := (b &&& 0xFFFFFFFFFFFFF).toNat
  let v := if ex == 0 then mulPow2 m (-1074) else mulPow2 (2 ^ 52 + m) ((ex : Int) - 1075)
  if ex == 0x7FF then 0 else if b >>> 63 == 1 then -v else v

/-- As `ratOf64` for `Float32`. -/
def ratOf32 (x : Float32) : Rat :=
  let b := x.toBits
  let ex := ((b >>> 23) &&& 0xFF).toNat
  let m := (b &&& 0x7FFFFF).toNat
  let v := if ex == 0 then mulPow2 m (-149) else mulPow2 (2 ^ 23 + m) ((ex : Int) - 150)
  if ex == 0xFF then 0 else if b >>> 31 == 1 then -v else v

def ratAbs (x : Rat) : Rat := if x < 0 then -x else x

/-! ### The checks -/

/-- `s + t = a + b` exactly and `|t| ≤ 2⁻⁵³ |s|`. -/
def okSum64 (a b : Float) (st : Float × Float) : Bool :=
  ratOf64 st.1 + ratOf64 st.2 == ratOf64 a + ratOf64 b &&
    ratAbs (ratOf64 st.2) * 2 ^ 53 ≤ ratAbs (ratOf64 st.1)

def okSum32 (a b : Float32) (st : Float32 × Float32) : Bool :=
  ratOf32 st.1 + ratOf32 st.2 == ratOf32 a + ratOf32 b &&
    ratAbs (ratOf32 st.2) * 2 ^ 24 ≤ ratAbs (ratOf32 st.1)

def okProd64 (a b : Float) (st : Float × Float) : Bool :=
  ratOf64 st.1 + ratOf64 st.2 == ratOf64 a * ratOf64 b &&
    ratAbs (ratOf64 st.2) * 2 ^ 53 ≤ ratAbs (ratOf64 st.1)

def okProd32 (a b : Float32) (st : Float32 × Float32) : Bool :=
  ratOf32 st.1 + ratOf32 st.2 == ratOf32 a * ratOf32 b &&
    ratAbs (ratOf32 st.2) * 2 ^ 24 ≤ ratAbs (ratOf32 st.1)

/-- TwoSum is exact for any order. -/
def twoSumOk64 (a b : Float) : Bool := okSum64 a b (IEEEBinary.twoSum a b)
def twoSumOk32 (a b : Float32) : Bool := okSum32 a b (IEEEBinary.twoSum a b)

/-- Fast2Sum with the larger operand first. -/
def fastOk64 (a b : Float) : Bool :=
  if ratAbs (ratOf64 b) ≤ ratAbs (ratOf64 a) then okSum64 a b (IEEEBinary.fastTwoSum a b)
  else okSum64 b a (IEEEBinary.fastTwoSum b a)
def fastOk32 (a b : Float32) : Bool :=
  if ratAbs (ratOf32 b) ≤ ratAbs (ratOf32 a) then okSum32 a b (IEEEBinary.fastTwoSum a b)
  else okSum32 b a (IEEEBinary.fastTwoSum b a)

def twoProdOk64 (a b : Float) : Bool := okProd64 a b (IEEEBinary.twoProd a b)
def twoProdOk32 (a b : Float32) : Bool := okProd32 a b (IEEEBinary.twoProd a b)

/-! ### Hard cases -/

/-- Operands of `Float`: ties, near-cancellation, the least and the largest subnormal, the least
normal, very different exponents, the largest finite number halved. -/
def cases64 : List Float :=
  [0.0, -0.0, 1.0, -1.0, 3.0, 0.1, -0.1, 1.0 + 2.220446049250313e-16, 1.0 - 1.1102230246251565e-16,
   9007199254740993.0, 4.9406564584124654e-324, -4.9406564584124654e-324, 2.225073858507201e-308,
   2.2250738585072014e-308, 1e-310, -1e-310, 1e300, -1e300, 1e-300, 123456789.123456789,
   4.0e307, -4.0e307, 0.5, 1.5, 3.0000000000000004]

def cases32 : List Float32 :=
  [0.0, -0.0, 1.0, -1.0, 3.0, 0.1, -0.1, 1.0 + 1.1920929e-07, 1.0 - 5.9604645e-08, 16777217.0,
   1e-45, -1e-45, 1.1754944e-38, 1e-40, -1e-40, 1e30, -1e30, 1e-30, 123456.789, 8.5e37, -8.5e37,
   0.5, 1.5]

#guard cases64.all fun a => cases64.all fun b => twoSumOk64 a b
#guard cases32.all fun a => cases32.all fun b => twoSumOk32 a b
#guard cases64.all fun a => cases64.all fun b => fastOk64 a b
#guard cases32.all fun a => cases32.all fun b => fastOk32 a b

/-- Products in the range where the error is a float (`|a b|` between `2⁻⁹⁶⁹` and the largest). -/
def prodRange64 (a b : Float) : Bool :=
  let p := ratAbs (ratOf64 a * ratOf64 b)
  p == 0 || (mulPow2 1 (-969) ≤ p && p ≤ mulPow2 1 1000)
def prodRange32 (a b : Float32) : Bool :=
  let p := ratAbs (ratOf32 a * ratOf32 b)
  p == 0 || (mulPow2 1 (-102) ≤ p && p ≤ mulPow2 1 120)

#guard cases64.all fun a => cases64.all fun b => !prodRange64 a b || twoProdOk64 a b
#guard cases32.all fun a => cases32.all fun b => !prodRange32 a b || twoProdOk32 a b

/-! ### Pseudo-random samples -/

/-- A pseudo-random bit pattern (a mixed LCG). -/
def sample (i : Nat) : UInt64 :=
  let s := (i.toUInt64 + 1) * 6364136223846793005 + 1442695040888963407
  let s := (s ^^^ (s >>> 29)) * 0xBF58476D1CE4E5B9
  s ^^^ (s >>> 32)

/-- `x` with its biased exponent replaced by `base + (r >>> sh)`. -/
def withExp64 (x base r sh : UInt64) : Float :=
  Float.ofBits ((x &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| ((base + (r >>> sh)) <<< 52))

def withExp32 (x base r sh : UInt32) : Float32 :=
  Float32.ofBits ((x &&& (0x807FFFFF : UInt32)) ||| ((base + (r >>> sh)) <<< 23))

/-- Operands of three families: exponents within 32 of each other around `0`; `b ≈ -a`; and
exponents near the subnormals (biased exponent `0 … 63`), where sums are exact. -/
def operands64 (i : Nat) : Float × Float :=
  let b := sample (2 * i)
  let b' := sample (2 * i + 1)
  match i % 3 with
  | 0 => (withExp64 b 1007 b 59, withExp64 b' 1007 b' 59)
  | 1 =>
    let x := withExp64 b 1000 b 58
    (x, Float.ofBits ((-x).toBits ^^^ (b' >>> 44)))
  | _ => (withExp64 b 0 b 58, withExp64 b' 0 b' 58)

def operands32 (i : Nat) : Float32 × Float32 :=
  let b := (sample (2 * i) >>> 11).toUInt32
  let b' := (sample (2 * i + 1) >>> 11).toUInt32
  match i % 3 with
  | 0 => (withExp32 b 115 b 28, withExp32 b' 115 b' 28)
  | 1 =>
    let x := withExp32 b 120 b 29
    (x, Float32.ofBits ((-x).toBits ^^^ (b' >>> 12)))
  | _ => (withExp32 b 0 b 26, withExp32 b' 0 b' 26)

/-- Operands for products: exponents within `±256` (`±32` for `Float32`) of `0`, so that the
product is in range. -/
def prodOperands64 (i : Nat) : Float × Float :=
  let b := sample (2 * i)
  let b' := sample (2 * i + 1)
  (withExp64 b 767 b 55, withExp64 b' 767 b' 55)

def prodOperands32 (i : Nat) : Float32 × Float32 :=
  let b := (sample (2 * i) >>> 11).toUInt32
  let b' := (sample (2 * i + 1) >>> 11).toUInt32
  (withExp32 b 95 b 26, withExp32 b' 95 b' 26)

def allOk (n : Nat) (f : Nat → Bool) : Bool := Id.run do
  for i in [0:n] do
    unless f i do return false
  return true

#guard allOk 6000 fun i => let (a, b) := operands64 i; twoSumOk64 a b
#guard allOk 6000 fun i => let (a, b) := operands32 i; twoSumOk32 a b
#guard allOk 6000 fun i => let (a, b) := operands64 i; fastOk64 a b
#guard allOk 6000 fun i => let (a, b) := operands32 i; fastOk32 a b
#guard allOk 6000 fun i => let (a, b) := prodOperands64 i; twoProdOk64 a b
#guard allOk 6000 fun i => let (a, b) := prodOperands32 i; twoProdOk32 a b

/-! ### Fast2Sum under the exponent condition

`fastTwoSum_spec_of_exponent_le`: `a = 0`, or `2^E ≤ |a|` and `|b| < 2^(E+1)`, i.e.
`|b| < 2 · (the largest power of two ≤ |a|)`. This includes `|b| > |a|` in one binade, both signs,
subnormal pairs and `a = ±0`. The rows below are checked against the hypothesis first, and the
number of rows with `|b| > |a|` that satisfy it is guarded. -/

/-- The largest power of two `≤ q`, for `q > 0`. -/
def floorPow2 (q : Rat) : Rat :=
  let e : Int := (Nat.log2 q.num.toNat : Int) - Nat.log2 q.den
  let c : Rat := if 0 ≤ e then ((2 ^ e.toNat : Nat) : Rat) else 1 / ((2 ^ (-e).toNat : Nat) : Rat)
  if c ≤ q then c else c / 2

/-- The exponent condition on exact values. -/
def expCond (a b : Rat) : Bool := a == 0 || ratAbs b < 2 * floorPow2 (ratAbs a)

/-- The hypothesis of `fastTwoSum_spec_of_exponent_le` implies the exactness of Fast2Sum. -/
def expOk64 (a b : Float) : Bool :=
  !expCond (ratOf64 a) (ratOf64 b) || okSum64 a b (IEEEBinary.fastTwoSum a b)
def expOk32 (a b : Float32) : Bool :=
  !expCond (ratOf32 a) (ratOf32 b) || okSum32 a b (IEEEBinary.fastTwoSum a b)

/-- The row satisfies the exponent condition with `|b| > |a|` (the case `fastTwoSum_spec` does not
cover). -/
def bigger64 (a b : Float) : Bool :=
  expCond (ratOf64 a) (ratOf64 b) && ratAbs (ratOf64 a) < ratAbs (ratOf64 b)
def bigger32 (a b : Float32) : Bool :=
  expCond (ratOf32 a) (ratOf32 b) && ratAbs (ratOf32 a) < ratAbs (ratOf32 b)

/-- Hard rows with `|b| > |a|` in one binade: `b` just below `2^(E+1)`, `a = 2^E`, ties,
subnormals, all signs. -/
def expEdge64 : List (Float × Float) :=
  [(1.0, 1.9999999999999998), (1.0, -1.9999999999999998), (-1.0, 1.9999999999999998),
   (-1.0, -1.9999999999999998), (1.5, 1.9999999999999998), (1.5, -1.75), (1.0000000000000002, 1.5),
   (1.0, 1.0000000000000002), (1.0, -1.0000000000000002), (3.0, 3.9999999999999996),
   (-3.0, 3.9999999999999996),
   (9.8813129168249309e-324, 1.4821969375237396e-323),
   (9.8813129168249309e-324, -1.4821969375237396e-323),
   (2.2250738585072014e-308, 4.0e-308), (2.2250738585072014e-308, -4.0e-308),
   (2.0e-308, 2.2e-308), (2.0e-308, -2.2e-308), (1e-310, 1.7e-310), (1e-310, -1.7e-310),
   (0.0, 1.0), (-0.0, -1e300), (0.0, 4.9406564584124654e-324),
   (1.1e301, 2.1e301), (-1.1e301, 2.1e301), (5.0e307, 8.9e307), (5.0e307, -8.9e307)]

def expEdge32 : List (Float32 × Float32) :=
  [(1.0, 1.9999999), (1.0, -1.9999999), (-1.0, 1.9999999), (-1.0, -1.9999999), (1.5, 1.9999999),
   (1.5, -1.75), (1.0000001, 1.5), (1.0, 1.0000001), (1.0, -1.0000001), (3.0, 3.9999998),
   (-3.0, 3.9999998), (2.8e-45, 4.2e-45), (2.8e-45, -4.2e-45), (1.1754944e-38, 2.0e-38),
   (1.1754944e-38, -2.0e-38), (1.1e-38, 1.17e-38), (1.1e-38, -1.17e-38), (1e-40, 1.1e-40),
   (1e-40, -1.1e-40), (0.0, 1.0), (-0.0, -1e30), (0.0, 1e-45), (1.3e30, 2.5e30), (-1.3e30, 2.5e30),
   (8.6e37, 1.7e38), (8.6e37, -1.7e38)]

#guard expEdge64.all fun (a, b) => expCond (ratOf64 a) (ratOf64 b) && okSum64 a b (IEEEBinary.fastTwoSum a b)
#guard expEdge32.all fun (a, b) => expCond (ratOf32 a) (ratOf32 b) && okSum32 a b (IEEEBinary.fastTwoSum a b)
#guard (expEdge64.filter fun (a, b) => bigger64 a b).length ≥ 16
#guard (expEdge32.filter fun (a, b) => bigger32 a b).length ≥ 16

/-- Pseudo-random rows, four families: both operands in one random binade (any signs, either
larger); both subnormal; `a = ±0`; one of the lowest binades (near the subnormals). -/
def expRows64 (i : Nat) : Float × Float :=
  let x := sample (3 * i)
  let y := sample (3 * i + 1)
  let r := sample (3 * i + 2)
  match i % 4 with
  | 0 => let e := (1000 : UInt64) + (r >>> 58)
         (withExp64 x e 0 0, withExp64 y e 0 0)
  | 1 => (withExp64 x 0 0 0, withExp64 y 0 0 0)
  | 2 => (Float.ofBits (x &&& 0x8000000000000000), withExp64 y 1007 r 59)
  | _ => let e := (1 : UInt64) + (r >>> 60)
         (withExp64 x e 0 0, withExp64 y e 0 0)

def expRows32 (i : Nat) : Float32 × Float32 :=
  let x := (sample (3 * i) >>> 11).toUInt32
  let y := (sample (3 * i + 1) >>> 11).toUInt32
  let r := (sample (3 * i + 2) >>> 11).toUInt32
  match i % 4 with
  | 0 => let e := (100 : UInt32) + (r >>> 27)
         (withExp32 x e 0 0, withExp32 y e 0 0)
  | 1 => (withExp32 x 0 0 0, withExp32 y 0 0 0)
  | 2 => (Float32.ofBits (x &&& 0x80000000), withExp32 y 115 r 28)
  | _ => let e := (1 : UInt32) + (r >>> 28)
         (withExp32 x e 0 0, withExp32 y e 0 0)

#guard allOk 8000 fun i => let (a, b) := expRows64 i; expOk64 a b
#guard allOk 8000 fun i => let (a, b) := expRows32 i; expOk32 a b
#guard (((List.range 8000).filter fun i => let (a, b) := expRows64 i; bigger64 a b).length) ≥ 2000
#guard (((List.range 8000).filter fun i => let (a, b) := expRows32 i; bigger32 a b).length) ≥ 2000
-- the zero rows satisfy the condition
#guard (((List.range 8000).filter fun i => let (a, b) := expRows64 i;
  ratOf64 a == 0 && expCond (ratOf64 a) (ratOf64 b)).length) ≥ 1000
#guard (((List.range 8000).filter fun i => let (a, b) := expRows32 i;
  ratOf32 a == 0 && expCond (ratOf32 a) (ratOf32 b)).length) ≥ 1000

/-! ### The magic number

`roundToIntMagic x = (x + c) - c`, `c = 1.5 · 2^(p-1)`, rounds to the nearest integer for
`|x| ≤ 2^(p-2)` (`IEEEBinary.roundToIntMagic_spec`). Ties go to the even integer (round to nearest
even), unlike `Float.round`, which rounds them away from zero. -/

#guard (IEEEBinary.magicConstant Float).toBits == 0x4338000000000000
#guard (IEEEBinary.magicConstant Float32).toBits == 0x4B400000

/-- The hypothesis `2^p` is a finite float of the theorem holds for `Float` and `Float32`. -/
example : IEEEBinary.TwoPowInRange Float (IEEEBinary.precision Float) := by
  unfold IEEEBinary.TwoPowInRange IEEEBinary.emin IEEEBinary.precision
  exact ⟨by decide +kernel, by decide +kernel⟩

example : IEEEBinary.TwoPowInRange Float32 (IEEEBinary.precision Float32) := by
  unfold IEEEBinary.TwoPowInRange IEEEBinary.emin IEEEBinary.precision
  exact ⟨by decide +kernel, by decide +kernel⟩

#guard (IEEEBinary.roundToIntMagic (0.5 : Float)).toBits == (0.0 : Float).toBits
#guard (IEEEBinary.roundToIntMagic (1.5 : Float)) == 2.0
#guard (IEEEBinary.roundToIntMagic (2.5 : Float)) == 2.0
#guard (IEEEBinary.roundToIntMagic (3.5 : Float)) == 4.0
#guard (IEEEBinary.roundToIntMagic (-0.5 : Float)).toBits == (0.0 : Float).toBits
#guard (IEEEBinary.roundToIntMagic (-1.5 : Float)) == -2.0
#guard (IEEEBinary.roundToIntMagic (-2.5 : Float)) == -2.0
#guard (IEEEBinary.roundToIntMagic (0.49999999999999994 : Float)).toBits == (0.0 : Float).toBits
#guard (IEEEBinary.roundToIntMagic (0.5000000000000001 : Float)) == 1.0
#guard (IEEEBinary.roundToIntMagic (3.7 : Float)) == 4.0
#guard (IEEEBinary.roundToIntMagic (-3.7 : Float)) == -4.0
-- the ends of the range `|x| ≤ 2^(p-2) = 2^51`
#guard (IEEEBinary.roundToIntMagic (2251799813685248.0 : Float)) == 2251799813685248.0
#guard (IEEEBinary.roundToIntMagic (-2251799813685248.0 : Float)) == -2251799813685248.0
#guard (IEEEBinary.roundToIntMagic (2251799813685247.5 : Float)) == 2251799813685248.0
#guard (IEEEBinary.roundToIntMagic (0.5 : Float32)).toBits == (0.0 : Float32).toBits
#guard (IEEEBinary.roundToIntMagic (1.5 : Float32)) == 2.0
#guard (IEEEBinary.roundToIntMagic (2.5 : Float32)) == 2.0
#guard (IEEEBinary.roundToIntMagic (-2.5 : Float32)) == -2.0
#guard (IEEEBinary.roundToIntMagic (3.7 : Float32)) == 4.0
#guard (IEEEBinary.roundToIntMagic (4194304.0 : Float32)) == 4194304.0
#guard (IEEEBinary.roundToIntMagic (-4194304.0 : Float32)) == -4194304.0

/-- Off the ties the magic number agrees with C `round`; on the ties it picks the even integer. -/
def magicOk64 (x : Float) : Bool :=
  let r := IEEEBinary.roundToIntMagic x
  let tie := x - Float.floor x == 0.5
  if tie then (r == Float.floor x || r == Float.ceil x) && (r / 2 == Float.floor (r / 2))
  else r == Float.round x

def magicOk32 (x : Float32) : Bool :=
  let r := IEEEBinary.roundToIntMagic x
  let tie := x - Float32.floor x == 0.5
  if tie then (r == Float32.floor x || r == Float32.ceil x) && (r / 2 == Float32.floor (r / 2))
  else r == Float32.round x

/-- Samples with `|x| ≤ 2^51`: fractions of all sizes. -/
def magicSample64 (i : Nat) : Float :=
  let b := sample i
  let x := withExp64 b 993 b 58
  if b &&& 1 == 1 then -x else x

def magicSample32 (i : Nat) : Float32 :=
  let b := (sample i >>> 11).toUInt32
  let x := withExp32 b 107 b 27
  if b &&& 1 == 1 then -x else x

#guard allOk 20000 fun i => magicOk64 (magicSample64 i)
#guard allOk 20000 fun i => magicOk32 (magicSample32 i)

/-! ### The exact value of a bit pattern

`toReal (Float.ofBits b) = bitsValue64 b` is `NumLean.Float64.toReal_ofBits` (and `bitsValue32`,
`Float32.toReal_ofBits`). `bitsValue64` is the library's reading of the fields; `ratOf64` above is an
independent one, from the bits of an actual `Float`: they agree on every sample, and on the
extreme patterns. -/

#guard bitsValue64 0x3FF0000000000000 == 1
#guard bitsValue64 0xBFF8000000000000 == -3 / 2
#guard bitsValue64 0x0000000000000001 == 1 / 2 ^ 1074
#guard bitsValue64 0x000FFFFFFFFFFFFF == (2 ^ 52 - 1) / 2 ^ 1074
#guard bitsValue64 0x0010000000000000 == 1 / 2 ^ 1022
#guard bitsValue64 0x7FEFFFFFFFFFFFFF == (2 ^ 53 - 1) * 2 ^ 971
#guard bitsValue64 0x7FF0000000000000 == 0
#guard bitsValue64 0x7FF8000000000000 == 0
#guard bitsValue64 0x8000000000000000 == 0
#guard bitsValue32 0x3F800000 == 1
#guard bitsValue32 0xC0400000 == -3
#guard bitsValue32 0x00000001 == 1 / 2 ^ 149
#guard bitsValue32 0x00800000 == 1 / 2 ^ 126
#guard bitsValue32 0x7F7FFFFF == (2 ^ 24 - 1) * 2 ^ 104
#guard bitsValue32 0x7F800000 == 0
#guard allOk 20000 fun i => bitsValue64 (sample i) == ratOf64 (Float.ofBits (sample i))
#guard allOk 20000 fun i =>
  bitsValue32 (sample i).toUInt32 == ratOf32 (Float32.ofBits (sample i).toUInt32)

end NumLean.Tests.IEEEErrorFree
