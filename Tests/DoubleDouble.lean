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

`mulF` (`mulF_spec`): `|z - x y| ≤ 2u²/(1-u)² |x y|` and `z` normalized, checked in exact ℚ on
pseudo-random `x`, `y` (exponents in the middle of the range, near `productBound`, near
`maxFinite / 2`) and on adversarial rows, for `Float` and `Float32`. For each row the hypotheses of
`mulF_spec` are checked too.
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

/-! ## `mulF` -/

/-- The data of a format that the `mulF` checks need: `p` the precision, `mkF sign e m` the float
`±(1 + m/2^(p-1)) 2^e` (`e` unbiased, `m` the fraction bits), `q` the exact value, `pb`, `mx` the
values of `productBound` and `maxFinite`, `lpb = log₂ pb`, `emax` the largest exponent. -/
structure Kit (F : Type) where
  p : Nat
  mkF : Bool → Int → UInt64 → F
  q : F → Rat
  isFin : F → Bool
  pb : Rat
  mx : Rat
  lpb : Int
  emax : Int

def kit64 : Kit Float where
  p := 53
  mkF s e m := Float.ofBits ((if s then (1 : UInt64) <<< 63 else 0) |||
    ((e + 1023).toNat.toUInt64 <<< 52) ||| (m &&& 0xFFFFFFFFFFFFF))
  q x := ofBits64 x.toBits
  isFin := Float.isFinite
  pb := 1 / 2 ^ 916
  mx := (2 ^ 53 - 1) * 2 ^ 971
  lpb := -916
  emax := 1023

def kit32 : Kit Float32 where
  p := 24
  mkF s e m := Float32.ofBits ((if s then (1 : UInt32) <<< 31 else 0) |||
    ((e + 127).toNat.toUInt32 <<< 23) ||| (m.toUInt32 &&& 0x7FFFFF))
  q x := ofBits32 x.toBits
  isFin := Float32.isFinite
  pb := 1 / 2 ^ 78
  mx := (2 ^ 24 - 1) * 2 ^ 104
  lpb := -78
  emax := 127

section Mul

variable {F : Type} [ROps F] [IEEEBinary F]

def Kit.val (k : Kit F) (x : DoubleDouble F) : Rat := k.q x.hi + k.q x.lo

def Kit.u (k : Kit F) : Rat := 1 / 2 ^ k.p

/-- `x` is normalized: finite parts, `hi + lo = hi` in `F` and `|lo| ≤ u |hi|`. -/
def Kit.normalized (k : Kit F) (x : DoubleDouble F) : Bool :=
  k.isFin x.hi && k.isFin x.lo && k.q (x.hi + x.lo) == k.q x.hi &&
    ratAbs (k.q x.lo) ≤ k.u * ratAbs (k.q x.hi)

/-- The hypotheses of `mulF_spec` for `x`, `y`. -/
def Kit.hyps (k : Kit F) (x : DoubleDouble F) (y : F) : Bool :=
  k.normalized x && k.isFin y && 2 * ratAbs (k.q x.hi * k.q y) ≤ k.mx &&
    (k.q x.hi * k.q y == 0 || k.pb ≤ ratAbs (k.q x.hi * k.q y))

/-- `|z - x y| / (u² |x y|)`, the error in units of `u² |x y|` (`0` for an exact zero). -/
def Kit.errUnits (k : Kit F) (x : DoubleDouble F) (y : F) : Rat :=
  let z := x.mulF y
  let xy := k.val x * k.q y
  let e := ratAbs (k.val z - xy)
  if xy == 0 then (if e == 0 then 0 else 1000000) else e / (k.u ^ 2 * ratAbs xy)

/-- The conclusion of `mulF_spec`. -/
def Kit.mulOk (k : Kit F) (x : DoubleDouble F) (y : F) : Bool :=
  k.hyps x y && k.normalized (x.mulF y) && k.errUnits x y * (1 - k.u) ^ 2 ≤ 2

/-- A normalized `x` from `hi` of exponent `e` and a random `lo` of exponent at most `e - d`
(`normalize` rounds `hi + lo`, so with `d = 1` the exponent of `x.hi` is not `e`; with
`d = p + 2` it is, as `|lo|` is below half an ulp of `hi`). -/
def Kit.mkX (k : Kit F) (b : UInt64) (b' : UInt64) (e : Int) (d : Nat := 1) : DoubleDouble F :=
  let hi := k.mkF (b &&& 1 == 1) e (b >>> 1)
  let lo := k.mkF (b' &&& 1 == 1) (e - d - ((b' >>> 59).toNat : Int)) (b' >>> 1)
  (DoubleDouble.mk hi lo).normalize

/-- A float of exponent `e`. -/
def Kit.mkY (k : Kit F) (b : UInt64) (e : Int) : F := k.mkF (b &&& 1 == 1) e (b >>> 1)

def randInt (b : UInt64) (lo : Int) (n : Nat) : Int := lo + ((b >>> 20).toNat % n : Nat)

/-- Exponents in the middle of the range. -/
def Kit.rowMid (k : Kit F) (i : Nat) : DoubleDouble F × F :=
  let e1 := randInt (sample (5 * i + 2)) (-16) 32
  let e2 := randInt (sample (5 * i + 3)) (-16) 32
  (k.mkX (sample (5 * i)) (sample (5 * i + 1)) e1, k.mkY (sample (5 * i + 4)) e2)

/-- `|hi y|` between `productBound` and `4 productBound`. -/
def Kit.rowUnder (k : Kit F) (i : Nat) (span : Nat) : DoubleDouble F × F :=
  let e1 := randInt (sample (5 * i + 2)) (-(span : Int)) (2 * span + 1)
  let e2 := k.lpb - e1 + ((sample (5 * i + 3) >>> 40).toNat % 2 : Nat)
  (k.mkX (sample (5 * i)) (sample (5 * i + 1)) e1 (k.p + 2), k.mkY (sample (5 * i + 4)) e2)

/-- `|hi y|` just below `2^emax`. -/
def Kit.rowOver (k : Kit F) (i : Nat) (span : Nat) : DoubleDouble F × F :=
  let e1 := (k.emax / 2 : Int) + randInt (sample (5 * i + 2)) (-(span : Int)) (2 * span + 1)
  let e2 := k.emax - 2 - e1 - ((sample (5 * i + 3) >>> 40).toNat % 2 : Nat)
  (k.mkX (sample (5 * i)) (sample (5 * i + 1)) e1 (k.p + 2), k.mkY (sample (5 * i + 4)) e2)

/-- `y` a power of two. -/
def Kit.rowPow2 (k : Kit F) (i : Nat) : DoubleDouble F × F :=
  let e1 := randInt (sample (5 * i + 2)) (-16) 32
  let e2 := randInt (sample (5 * i + 3)) (-16) 32
  (k.mkX (sample (5 * i)) (sample (5 * i + 1)) e1, k.mkF (sample (5 * i + 4) &&& 1 == 1) e2 0)

/-- `x.lo = 0`. -/
def Kit.rowLoZero (k : Kit F) (i : Nat) : DoubleDouble F × F :=
  let (x, y) := k.rowMid i
  (DoubleDouble.ofF x.hi, y)

/-- `x.lo` chosen to cancel the error `cl1` of the product `hi y`: `lo = fl(-cl1 / y)`. -/
def Kit.rowCancel (k : Kit F) (i : Nat) : DoubleDouble F × F :=
  let (x, y) := k.rowMid i
  let cl1 := (IEEEBinary.twoProd x.hi y).2
  ((DoubleDouble.mk x.hi (-cl1 / y)).normalize, y)

def Kit.allMul (k : Kit F) (n : Nat) (row : Nat → DoubleDouble F × F) : Bool :=
  allOk n fun i => let (x, y) := row i; k.mulOk x y

/-- The largest `errUnits` over the rows. -/
def Kit.maxUnits (k : Kit F) (n : Nat) (row : Nat → DoubleDouble F × F) : Rat := Id.run do
  let mut m : Rat := 0
  for i in [0:n] do
    let (x, y) := row i
    m := max m (k.errUnits x y)
  return m

/-- Adversarial rows, in all sign combinations of `hi`, `lo`, `y`: `|hi y|` exactly `maxFinite / 2`
(the limit of `hover`) and exactly `productBound` (the limit of `hunder`), with `lo` of the
largest size that keeps the exponent of `hi` (and with `lo = 0`), and all-ones fractions. -/
def Kit.edgeRows (k : Kit F) : List (DoubleDouble F × F) :=
  let ones : UInt64 := 0xFFFFFFFFFFFFFFFF
  let em := (k.emax - 1) / 2
  -- (exponent of `hi`, fraction of `hi`, `lo ≠ 0`, exponent of `y`, fraction of `y`)
  let bases : List (Int × UInt64 × Bool × Int × UInt64) :=
    [(em, ones, true, em, 0), (em, ones, false, em, 0), (em, 0, true, em, ones),
     (em, 0, false, em, ones),
     (-50, 0, true, k.lpb + 50, 0), (-50, 0, false, k.lpb + 50, 0),
     (-50, ones, true, k.lpb + 50, 0), (-50, 0, true, k.lpb + 50, ones),
     (0, 0, true, k.lpb, 0), (0, ones, true, k.lpb, 0),
     (k.lpb / 2, 0, true, k.lpb - k.lpb / 2, 0), (3, ones, true, 5, 0), (3, ones, true, 5, ones)]
  let signs := [false, true]
  bases.flatMap fun (e1, hm, hasLo, e2, ym) =>
    signs.flatMap fun sx => signs.flatMap fun sl => signs.map fun sy =>
      let lo := if hasLo then k.mkF sl (e1 - (k.p : Int) - 2) ones else 0
      ((DoubleDouble.mk (k.mkF sx e1 hm) lo).normalize, k.mkF sy e2 ym)

/-- Rows with an exact zero: `x = 0`, `y = 0`, `y = -0`, `x.lo = 0`. -/
def Kit.zeroRows (k : Kit F) : List (DoubleDouble F × F) :=
  let a := k.mkF false 3 0x123456789ABCD
  let y := k.mkF true (-2) 0xFEDCBA987654
  [(DoubleDouble.ofF 0, y), (DoubleDouble.ofF 0, 0), (DoubleDouble.ofF a, 0),
   (DoubleDouble.ofF a, -0), (DoubleDouble.mk 0 0, y), (DoubleDouble.ofF (-a), 0),
   ((DoubleDouble.mk a (k.mkF true (3 - (k.p : Int) - 2) 0x2468ACE)).normalize, 0)]

end Mul

/-! Largest observed error `|z - x y| / (u² |x y|)` over the 6000 rows of each family, for the
record (the bound `2 / (1 - u)²` is `2.000…`):

| family            | `Float` | `Float32` |
|-------------------|---------|-----------|
| `rowMid`          | 1.606   | 1.615     |
| `rowUnder`        | 0.839   | 0.850     |
| `rowOver`         | 0.839   | 0.850     |
| `rowPow2`         | 0       | 0         |
| `rowLoZero`       | 0       | 0         |
| `rowCancel`       | 0       | 0         |

`rowUnder` and `rowOver` have `|lo| < u/2 |hi|`, so they are less adversarial than `rowMid` (where
`normalize` makes `lo` as large as `u |hi|`). `edgeRows` and `zeroRows` are exact to the 3rd decimal. -/

#guard kit64.allMul 6000 kit64.rowMid
#guard kit64.allMul 6000 (kit64.rowUnder · 100)
#guard kit64.allMul 6000 (kit64.rowOver · 10)
#guard kit64.allMul 6000 kit64.rowPow2
#guard kit64.allMul 6000 kit64.rowLoZero
#guard kit64.allMul 6000 kit64.rowCancel

#guard kit32.allMul 6000 kit32.rowMid
#guard kit32.allMul 6000 (kit32.rowUnder · 30)
#guard kit32.allMul 6000 (kit32.rowOver · 10)
#guard kit32.allMul 6000 kit32.rowPow2
#guard kit32.allMul 6000 kit32.rowLoZero
#guard kit32.allMul 6000 kit32.rowCancel

#guard kit64.edgeRows.all fun (x, y) => kit64.mulOk x y
#guard kit64.zeroRows.all fun (x, y) => kit64.mulOk x y
#guard kit32.edgeRows.all fun (x, y) => kit32.mulOk x y
#guard kit32.zeroRows.all fun (x, y) => kit32.mulOk x y

end NumLean.Tests.DoubleDouble
