/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.DoubleDouble
public import NumLean.Scalar.DoubleDoubleLemmas
public import NumLean.Scalar.DoubleDouble.Spec
public import NumLean.Rounding.Internal.IEEE.OfBits
public import NumLean.Rounding.Instances
public meta import NumLean.Scalar.DoubleDouble
public meta import NumLean.Rounding.Internal.IEEE.OfBits
public meta import NumLean.Rounding.Instances

/-!
# Tests of `NumLean.Scalar.DoubleDouble`, its specifications and lemmas

`ofFloat` keeps the value, and `normalize` of a pair with `|lo| ≤ |hi|` keeps the exact value
(`normalize_spec`) and returns a normalized pair: `hi + lo = hi` computed in `F` (so `hi` is a
nearest float of `hi + lo`) and `|lo| ≤ u |hi|`. Checked on `Float` and `Float32` in exact
rational arithmetic, read off the bits (`bitsValue64`, `bitsValue32`), on pseudo-random pairs.

`mulF` (`mulF_spec`): `|z - x y| ≤ 2u²/(1-u)² |x y|` and `z` normalized, checked in exact ℚ on
pseudo-random `x`, `y` (exponents in the middle of the range, near `productBound`, near
`maxFinite / 2`) and on adversarial rows, for `Float` and `Float32`. For each row the hypotheses of
`mulF_spec` are checked too.

`mul` (`mul_spec`), double-double times double-double: `|z - x y| ≤ 6u²/(1-4u) |x y|` and `z`
normalized, on the same kinds of rows (`Kit.mulDD…`, `ddRows…`).

`add` (`add_spec`): `|z - (x + y)| ≤ 5u²/(1-4u) |x + y|` and `z` normalized, on all inputs, with
counting guards that every sub-case of the proof is reached (`Kit.addCase`): random pairs of all
relative sizes and signs, high parts cancelling in the Sterbenz range with dominating low parts
(`|c| > |sh|`), `x = -y` (exactly `0`), zero low parts, subnormal operands, high parts near
`maxFinite / 4`, JMP's worst case (`≈ 3 u²`) and a row where `sh + th = 0` (`Kit.vhZeroRow`).
-/

@[expose] public section

namespace NumLean.Tests.DoubleDouble

open NumLean

def ratAbs (x : Rat) : Rat := if x < 0 then -x else x

def val64 (x : DoubleDouble Float) : Rat := bitsValue64 x.hi.toBits + bitsValue64 x.lo.toBits
def val32 (x : DoubleDouble Float32) : Rat := bitsValue32 x.hi.toBits + bitsValue32 x.lo.toBits

def normalized64 (x : DoubleDouble Float) : Bool :=
  x.hi + x.lo == x.hi && ratAbs (bitsValue64 x.lo.toBits) * 2 ^ 53 ≤ ratAbs (bitsValue64 x.hi.toBits)
def normalized32 (x : DoubleDouble Float32) : Bool :=
  x.hi + x.lo == x.hi && ratAbs (bitsValue32 x.lo.toBits) * 2 ^ 24 ≤ ratAbs (bitsValue32 x.hi.toBits)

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
  if ratAbs (bitsValue64 y.toBits) ≤ ratAbs (bitsValue64 x.toBits) then ⟨x, y⟩ else ⟨y, x⟩

def pair32 (i : Nat) : DoubleDouble Float32 :=
  let b := (sample (2 * i) >>> 11).toUInt32
  let b' := (sample (2 * i + 1) >>> 11).toUInt32
  let x := withExp32 b 115 b 28
  let y := withExp32 b' 115 b' 28
  if ratAbs (bitsValue32 y.toBits) ≤ ratAbs (bitsValue32 x.toBits) then ⟨x, y⟩ else ⟨y, x⟩

def allOk (n : Nat) (f : Nat → Bool) : Bool := Id.run do
  for i in [0:n] do
    unless f i do return false
  return true

#guard allOk 6000 fun i => let a := withExp64 (sample i) 1007 (sample i) 59
  val64 (DoubleDouble.ofFloat a) == bitsValue64 a.toBits && normalized64 (DoubleDouble.ofFloat a)
#guard allOk 6000 fun i => let a := withExp32 (sample i).toUInt32 115 (sample i).toUInt32 28
  val32 (DoubleDouble.ofFloat a) == bitsValue32 a.toBits && normalized32 (DoubleDouble.ofFloat a)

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
  q x := bitsValue64 x.toBits
  isFin := Float.isFinite
  pb := 1 / 2 ^ 916
  mx := (2 ^ 53 - 1) * 2 ^ 971
  lpb := -916
  emax := 1023

def kit32 : Kit Float32 where
  p := 24
  mkF s e m := Float32.ofBits ((if s then (1 : UInt32) <<< 31 else 0) |||
    ((e + 127).toNat.toUInt32 <<< 23) ||| (m.toUInt32 &&& 0x7FFFFF))
  q x := bitsValue32 x.toBits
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
  (DoubleDouble.ofFloat x.hi, y)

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
  [(DoubleDouble.ofFloat 0, y), (DoubleDouble.ofFloat 0, 0), (DoubleDouble.ofFloat a, 0),
   (DoubleDouble.ofFloat a, -0), (DoubleDouble.mk 0 0, y), (DoubleDouble.ofFloat (-a), 0),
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

/-! ## `mul` (double-double times double-double) -/

section MulDD

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The hypotheses of `mul_spec`. -/
def Kit.hypsDD (k : Kit F) (x y : DoubleDouble F) : Bool :=
  k.normalized x && k.normalized y && 2 * ratAbs (k.q x.hi * k.q y.hi) ≤ k.mx &&
    (k.q x.hi * k.q y.hi == 0 || k.pb ≤ ratAbs (k.q x.hi * k.q y.hi))

/-- `|z - x y| / (u² |x y|)` for `z = x.mul y` (`0` for an exact zero). -/
def Kit.errUnitsDD (k : Kit F) (x y : DoubleDouble F) : Rat :=
  let z := x.mul y
  let xy := k.val x * k.val y
  let e := ratAbs (k.val z - xy)
  if xy == 0 then (if e == 0 then 0 else 1000000) else e / (k.u ^ 2 * ratAbs xy)

/-- The conclusion of `mul_spec`: the bound is `6 / (1 - 4 u)` in units of `u² |x y|`. -/
def Kit.mulDDOk (k : Kit F) (x y : DoubleDouble F) : Bool :=
  k.hypsDD x y && k.normalized (x.mul y) && k.errUnitsDD x y * (1 - 4 * k.u) ≤ 6

def Kit.allMulDD (k : Kit F) (n : Nat) (row : Nat → DoubleDouble F × DoubleDouble F) : Bool :=
  allOk n fun i => let (x, y) := row i; k.mulDDOk x y

/-- The largest `errUnitsDD` over the rows. -/
def Kit.maxUnitsDD (k : Kit F) (n : Nat) (row : Nat → DoubleDouble F × DoubleDouble F) : Rat :=
  Id.run do
    let mut m : Rat := 0
    for i in [0:n] do
      let (x, y) := row i
      m := max m (k.errUnitsDD x y)
    return m

/-- Exponents in the middle of the range. -/
def Kit.ddMid (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let e1 := randInt (sample (8 * i + 4)) (-16) 32
  let e2 := randInt (sample (8 * i + 5)) (-16) 32
  (k.mkX (sample (8 * i)) (sample (8 * i + 1)) e1, k.mkX (sample (8 * i + 2)) (sample (8 * i + 3)) e2)

/-- `|hi hi'|` between `productBound` and `4 productBound`. -/
def Kit.ddUnder (k : Kit F) (i : Nat) (span : Nat) : DoubleDouble F × DoubleDouble F :=
  let e1 := randInt (sample (8 * i + 4)) (-(span : Int)) (2 * span + 1)
  let e2 := k.lpb - e1 + ((sample (8 * i + 5) >>> 40).toNat % 2 : Nat)
  (k.mkX (sample (8 * i)) (sample (8 * i + 1)) e1 (k.p + 2),
    k.mkX (sample (8 * i + 2)) (sample (8 * i + 3)) e2 (k.p + 2))

/-- `|hi hi'|` just below `2^emax`. -/
def Kit.ddOver (k : Kit F) (i : Nat) (span : Nat) : DoubleDouble F × DoubleDouble F :=
  let e1 := (k.emax / 2 : Int) + randInt (sample (8 * i + 4)) (-(span : Int)) (2 * span + 1)
  let e2 := k.emax - 2 - e1 - ((sample (8 * i + 5) >>> 40).toNat % 2 : Nat)
  (k.mkX (sample (8 * i)) (sample (8 * i + 1)) e1 (k.p + 2),
    k.mkX (sample (8 * i + 2)) (sample (8 * i + 3)) e2 (k.p + 2))

/-- `x.lo = 0`. -/
def Kit.ddLoZeroX (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let (x, y) := k.ddMid i
  (DoubleDouble.ofFloat x.hi, y)

/-- `y.lo = 0`. -/
def Kit.ddLoZeroY (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let (x, y) := k.ddMid i
  (x, DoubleDouble.ofFloat y.hi)

/-- The cross terms cancel: `β = fl(-α b / a)`, so `a β + α b ≈ 0`. -/
def Kit.ddCancel (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let (x, y) := k.ddMid i
  (x, (DoubleDouble.mk y.hi (-(x.lo * y.hi) / x.hi)).normalize)

/-- `x = y`. -/
def Kit.ddSquare (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let (x, _) := k.ddMid i
  (x, x)

/-- Adversarial rows in all sign combinations of the four parts: `|hi hi'|` exactly
`maxFinite / 2` and exactly `productBound`, `lo`s of the largest size that keeps the exponent of
`hi` (below `2^emin`, their product underflows for the `productBound` rows), all-ones fractions. -/
def Kit.ddEdgeRows (k : Kit F) : List (DoubleDouble F × DoubleDouble F) :=
  let ones : UInt64 := 0xFFFFFFFFFFFFFFFF
  let em := (k.emax - 1) / 2
  -- (exponent of `hi`, its fraction, `lo ≠ 0`) for `x` and `y`
  let bases : List ((Int × UInt64 × Bool) × (Int × UInt64 × Bool)) :=
    [((em, ones, true), (em, 0, true)), ((em, 0, true), (em, ones, true)),
     ((em, ones, false), (em, 0, true)), ((em, 0, true), (em, ones, false)),
     ((em, ones, true), (em, 0, false)),
     ((-50, 0, true), (k.lpb + 50, 0, true)), ((-50, ones, true), (k.lpb + 50, 0, true)),
     ((-50, 0, true), (k.lpb + 50, ones, true)), ((-50, ones, true), (k.lpb + 50, ones, true)),
     ((0, 0, true), (k.lpb, 0, true)), ((0, ones, true), (k.lpb, ones, true)),
     ((k.lpb / 2, 0, true), (k.lpb - k.lpb / 2, 0, true)),
     ((3, ones, true), (5, ones, true)), ((3, ones, true), (3, ones, true))]
  let signs := [false, true]
  let mkx (e : Int) (hm : UInt64) (hasLo : Bool) (sh sl : Bool) : DoubleDouble F :=
    let lo := if hasLo then k.mkF sl (e - (k.p : Int) - 2) ones else 0
    (DoubleDouble.mk (k.mkF sh e hm) lo).normalize
  bases.flatMap fun ((e1, h1, l1), (e2, h2, l2)) =>
    signs.flatMap fun s1 => signs.flatMap fun s2 => signs.flatMap fun s3 => signs.map fun s4 =>
      (mkx e1 h1 l1 s1 s2, mkx e2 h2 l2 s3 s4)

/-- Rows with an exact zero. -/
def Kit.ddZeroRows (k : Kit F) : List (DoubleDouble F × DoubleDouble F) :=
  let a := k.mkF false 3 0x123456789ABCD
  let y := k.mkF true (-2) 0xFEDCBA987654
  let xl := (DoubleDouble.mk a (k.mkF true (3 - (k.p : Int) - 2) 0x2468ACE)).normalize
  [(DoubleDouble.ofFloat 0, DoubleDouble.ofFloat 0), (DoubleDouble.ofFloat a, DoubleDouble.ofFloat 0),
   (xl, DoubleDouble.ofFloat 0), (DoubleDouble.ofFloat 0, xl), (xl, DoubleDouble.mk 0 0),
   (DoubleDouble.ofFloat (-a), DoubleDouble.ofFloat (-0)), (DoubleDouble.ofFloat 0, DoubleDouble.ofFloat y)]

end MulDD

/-! Largest observed error `|z - x y| / (u² |x y|)` of `mul` over the 6000 rows of each family, for
the record (the bound `6 / (1 - 4u)` is `6.000…`; all rows stay below JMP's `5`):

| family                 | `Float` | `Float32` |
|------------------------|---------|-----------|
| `ddMid`                | 2.669   | 2.613     |
| `ddUnder`              | 1.348   | 1.547     |
| `ddOver`               | 1.391   | 1.033     |
| `ddLoZeroX`            | 1.842   | 1.824     |
| `ddLoZeroY`            | 1.741   | 1.602     |
| `ddCancel`             | 2.581   | 2.552     |
| `ddSquare`             | 3.073   | 3.080     |
| `ddEdgeRows` (224)     | 0.750   | 0.750     |

`ddUnder` and `ddOver` have `|lo| < u/2 |hi|`, so they are less adversarial than `ddMid`. -/

#guard kit64.allMulDD 6000 kit64.ddMid
#guard kit64.allMulDD 6000 (kit64.ddUnder · 100)
#guard kit64.allMulDD 6000 (kit64.ddOver · 10)
#guard kit64.allMulDD 6000 kit64.ddLoZeroX
#guard kit64.allMulDD 6000 kit64.ddLoZeroY
#guard kit64.allMulDD 6000 kit64.ddCancel
#guard kit64.allMulDD 6000 kit64.ddSquare
#guard kit64.ddEdgeRows.all fun (x, y) => kit64.mulDDOk x y
#guard kit64.ddZeroRows.all fun (x, y) => kit64.mulDDOk x y

#guard kit32.allMulDD 6000 kit32.ddMid
#guard kit32.allMulDD 6000 (kit32.ddUnder · 30)
#guard kit32.allMulDD 6000 (kit32.ddOver · 10)
#guard kit32.allMulDD 6000 kit32.ddLoZeroX
#guard kit32.allMulDD 6000 kit32.ddLoZeroY
#guard kit32.allMulDD 6000 kit32.ddCancel
#guard kit32.allMulDD 6000 kit32.ddSquare
#guard kit32.ddEdgeRows.all fun (x, y) => kit32.mulDDOk x y
#guard kit32.ddZeroRows.all fun (x, y) => kit32.mulDDOk x y

/-! ## `add` (double-double plus double-double) -/

section Add

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The hypotheses of `add_spec`: normalized operands and `2 (|a| + |b|) ≤ maxFinite F`. -/
def Kit.hypsAdd (k : Kit F) (x y : DoubleDouble F) : Bool :=
  k.normalized x && k.normalized y && 2 * (ratAbs (k.q x.hi) + ratAbs (k.q y.hi)) ≤ k.mx

/-- `a + b` is not a float, that is, it rounds (it is finite by `hover`): the case of
`add_spec_of_not_isBinaryFloat`. -/
def Kit.highRounds (k : Kit F) (x y : DoubleDouble F) : Bool :=
  k.q (x.hi + y.hi) != k.q x.hi + k.q y.hi

/-- `|c| > |sh|`: the sum of the low-order terms is larger than the rounded sum of the high parts. -/
def Kit.cAboveSh (k : Kit F) (x y : DoubleDouble F) : Bool :=
  let s := IEEEBinary.twoSum x.hi y.hi
  let t := IEEEBinary.twoSum x.lo y.lo
  ratAbs (k.q s.1) < ratAbs (k.q (s.2 + t.1))

/-- `|z - (x + y)| / (u² |x + y|)` for `z = x.add y` (`0` for an exact zero). -/
def Kit.errUnitsAdd (k : Kit F) (x y : DoubleDouble F) : Rat :=
  let z := x.add y
  let s := k.val x + k.val y
  let e := ratAbs (k.val z - s)
  if s == 0 then (if e == 0 then 0 else 1000000) else e / (k.u ^ 2 * ratAbs s)

/-- The conclusion of `add_spec`: the bound is `5 / (1 - 4 u)` in units of
`u² |x + y|`. -/
def Kit.addOk (k : Kit F) (x y : DoubleDouble F) : Bool :=
  k.hypsAdd x y && k.normalized (x.add y) && k.errUnitsAdd x y * (1 - 4 * k.u) ≤ 5

def Kit.allAdd (k : Kit F) (n : Nat) (row : Nat → DoubleDouble F × DoubleDouble F) : Bool :=
  allOk n fun i => let (x, y) := row i; k.addOk x y

/-- The number of rows that satisfy `P`. -/
def countRows (n : Nat) (row : Nat → DoubleDouble F × DoubleDouble F)
    (P : DoubleDouble F → DoubleDouble F → Bool) : Nat := Id.run do
  let mut c := 0
  for i in [0:n] do
    let (x, y) := row i
    if P x y then c := c + 1
  return c

/-- The largest `errUnitsAdd` over the rows. -/
def Kit.maxUnitsAdd (k : Kit F) (n : Nat) (row : Nat → DoubleDouble F × DoubleDouble F) : Rat :=
  Id.run do
    let mut m : Rat := 0
    for i in [0:n] do
      let (x, y) := row i
      m := max m (k.errUnitsAdd x y)
    return m

/-- Random pairs of all relative sizes and signs: the exponent of `y` is up to `2p + 4` above or
below the one of `x`. The low parts have full `p`-bit fractions and exponents `p` to `p + 31` below
the high part (`mkX … p`), so that the exact sum does not fit in a double-double. -/
def Kit.addMid (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let e1 := randInt (sample (8 * i + 4)) (-16) 32
  let e2 := e1 + randInt (sample (8 * i + 5)) (-((2 * k.p + 4 : Nat) : Int)) (4 * k.p + 9)
  (k.mkX (sample (8 * i)) (sample (8 * i + 1)) e1 k.p,
    k.mkX (sample (8 * i + 2)) (sample (8 * i + 3)) e2 k.p)

/-- Random pairs with exponents within 2 of each other (low parts as in `addMid`). -/
def Kit.addClose (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let e1 := randInt (sample (8 * i + 4)) (-16) 32
  let e2 := e1 + randInt (sample (8 * i + 5)) (-2) 5
  (k.mkX (sample (8 * i)) (sample (8 * i + 1)) e1 k.p,
    k.mkX (sample (8 * i + 2)) (sample (8 * i + 3)) e2 k.p)

/-- High parts of opposite signs in the Sterbenz range, cancelling exactly or up to a few ulps
(in one binade, or on both sides of a power of two), with low parts of the largest size the
normalization allows: the low parts dominate, and often `|c| > |sh|`. -/
def Kit.addSterbenz (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let ones : UInt64 := 0xFFFFFFFFFFFFFFFF
  let b0 := sample (8 * i)
  let b4 := sample (8 * i + 4)
  let e := randInt b4 (-16) 32
  let s := b0 &&& 1 == 1
  let m := b0 >>> 1
  let δ := (b4 >>> 50) % 8
  let (a, b) :=
    if (b4 >>> 60) &&& 1 == 0 then (k.mkF s e m, k.mkF (!s) e (m + δ))
    else (k.mkF s e δ, k.mkF (!s) (e - 1) (ones - ((b4 >>> 54) % 8)))
  let lo (bb : UInt64) : F := k.mkF (bb &&& 1 == 1) (e - k.p - ((bb >>> 59) % 3).toNat) (bb >>> 1)
  ((DoubleDouble.mk a (lo (sample (8 * i + 1)))).normalize,
    (DoubleDouble.mk b (lo (sample (8 * i + 2)))).normalize)

/-- `y = -x`. -/
def Kit.addNeg (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let (x, _) := k.addMid i
  (x, ⟨-x.hi, -x.lo⟩)

/-- Zero low parts. -/
def Kit.addLoZero (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let (x, y) := k.addMid i
  (DoubleDouble.ofFloat x.hi, DoubleDouble.ofFloat y.hi)

/-- Subnormal and small normal operands: the exponents of the high parts are from just below the
smallest normal exponent (`lpb - 2p`) to `p + 4` above it; low parts are often subnormal. -/
def Kit.addSub (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let base := k.lpb - 2 * (k.p : Int)
  let e1 := randInt (sample (8 * i + 4)) (base - 2) (k.p + 6)
  let e2 := randInt (sample (8 * i + 5)) (base - 2) (k.p + 6)
  (k.mkX (sample (8 * i)) (sample (8 * i + 1)) e1 k.p,
    k.mkX (sample (8 * i + 2)) (sample (8 * i + 3)) e2 k.p)

/-- High parts near `maxFinite / 4` (exponent `emax - 2`, and the second operand up to `2p + 4`
binades lower), low parts below half an ulp so that `normalize` keeps the high part. -/
def Kit.addBig (k : Kit F) (i : Nat) : DoubleDouble F × DoubleDouble F :=
  let e1 := k.emax - 2
  let e2 := k.emax - 2 - randInt (sample (8 * i + 5)) 0 (2 * k.p + 5)
  (k.mkX (sample (8 * i)) (sample (8 * i + 1)) e1 (k.p + 2),
    k.mkX (sample (8 * i + 2)) (sample (8 * i + 3)) e2 (k.p + 2))

/-- JMP's worst case `x = (1, u - u²)`, `y = (-1/2 + u/2, -u²/2 + u³)`. -/
def Kit.jmpWorst (k : Kit F) : DoubleDouble F × DoubleDouble F :=
  let ones : UInt64 := 0xFFFFFFFFFFFFFFFF
  (⟨k.mkF false 0 0, k.mkF false (-(k.p : Int) - 1) ones⟩,
    ⟨k.mkF true (-2) ones, k.mkF true (-2 * (k.p : Int) - 2) (ones <<< 1)⟩)

/-- `|c| > |sh|`: `x = (1, u - u²)`, `y = (-(1 - u), u/2 - u²)`; `a + b = u` is exact and
`α + β ≈ 3u/2`. -/
def Kit.cRow (k : Kit F) : DoubleDouble F × DoubleDouble F :=
  let ones : UInt64 := 0xFFFFFFFFFFFFFFFF
  (⟨k.mkF false 0 0, k.mkF false (-(k.p : Int) - 1) ones⟩,
    ⟨k.mkF true (-1) ones, k.mkF false (-(k.p : Int) - 2) (ones <<< 1)⟩)

/-- The sub-case of `add_spec` a row is in: `0` if `a + b` rounds (`add_spec_of_not_isBinaryFloat`),
else (`add_spec_of_isBinaryFloat`, `sh = a + b`, `c = th`) `1` if `2 |th| ≤ |sh|`, `2` if
`|sh| < 2 |th|` without cancellation in `sh + th`, `3` if `|sh + th| < |th|` (the result is exact),
`4` if moreover `sh + th = 0` and `tl ≠ 0` (the final Fast2Sum has a zero high part). -/
def Kit.addCase (k : Kit F) (x y : DoubleDouble F) : Nat :=
  let sh := k.q (x.hi + y.hi)
  let t := IEEEBinary.twoSum x.lo y.lo
  let th := k.q t.1
  if k.highRounds x y then 0
  else if 2 * ratAbs th ≤ ratAbs sh then 1
  else if ratAbs th ≤ ratAbs (sh + th) then 2
  else if sh + th == 0 && k.q t.2 != 0 then 4
  else 3

/-- `|sh| < 2 |th|` and `sh + th = 0` with `tl ≠ 0`: `x = (1, -u/2)`, `y = (-(1 - u), -(u/2 - u²/2))`
gives `sh = u`, `th = -u`, `tl = u²/2`, and the exact result `u²/2`. -/
def Kit.vhZeroRow (k : Kit F) : DoubleDouble F × DoubleDouble F :=
  let ones : UInt64 := 0xFFFFFFFFFFFFFFFF
  (⟨k.mkF false 0 0, k.mkF true (-(k.p : Int) - 1) 0⟩,
    ⟨k.mkF true (-1) ones, k.mkF true (-(k.p : Int) - 2) ones⟩)


/-- Adversarial rows in all sign combinations of the four parts: both high parts `maxFinite / 4`
(the limit of `hover`) or `maxFinite / 4` against `2^(emax - 2)`, with the largest low parts that
keep the high parts, `x = -y` there, the smallest subnormal, and zeros. -/
def Kit.addEdgeRows (k : Kit F) : List (DoubleDouble F × DoubleDouble F) :=
  let ones : UInt64 := 0xFFFFFFFFFFFFFFFF
  let e := k.emax - 2
  let signs := [false, true]
  let mkx (hm : UInt64) (hasLo : Bool) (sh sl : Bool) : DoubleDouble F :=
    let lo := if hasLo then k.mkF sl (e - (k.p : Int) - 2) ones else 0
    (DoubleDouble.mk (k.mkF sh e hm) lo).normalize
  let big := [(ones, true, ones, true), (ones, false, ones, true), (ones, true, 0, true),
    (0, true, ones, false)].flatMap fun (h1, l1, h2, l2) =>
      signs.flatMap fun s1 => signs.flatMap fun s2 => signs.flatMap fun s3 => signs.map fun s4 =>
        (mkx h1 l1 s1 s2, mkx h2 l2 s3 s4)
  let tiny : F := k.mkF false (k.lpb - 3 * (k.p : Int)) 1
  let a := k.mkF false 3 0x123456789ABCD
  let xl := (DoubleDouble.mk a (k.mkF true (3 - (k.p : Int) - 2) 0x2468ACE)).normalize
  big ++ [(DoubleDouble.ofFloat tiny, DoubleDouble.ofFloat tiny), (DoubleDouble.ofFloat tiny, DoubleDouble.ofFloat (-tiny)),
    (DoubleDouble.ofFloat 0, DoubleDouble.ofFloat 0), (DoubleDouble.ofFloat 0, DoubleDouble.ofFloat (-0)),
    (xl, DoubleDouble.ofFloat 0), (DoubleDouble.ofFloat 0, xl), (xl, ⟨-xl.hi, -xl.lo⟩),
    (DoubleDouble.ofFloat a, DoubleDouble.ofFloat (-a)), (xl, DoubleDouble.ofFloat (-a)),
    k.jmpWorst, k.cRow, k.vhZeroRow]

end Add

/-! Largest observed error `|z - (x + y)| / (u² |x + y|)` of `add` over the 6000 rows of each family,
for the record (the bound `5 / (1 - 4u)` is `5.000…`; JMP's bound is `3 / (1 - 4u)`):

| family                 | `Float`            | `Float32`  |
|------------------------|--------------------|------------|
| `addMid`               | 1.155              | 1.207      |
| `addClose`             | 1.227              | 1.484      |
| `addSterbenz`          | 0                  | 0          |
| `addNeg`               | 0                  | 0          |
| `addLoZero`            | 0                  | 0          |
| `addSub`               | 0.988              | 0.936      |
| `addBig`               | 0.881              | 0.938      |
| `addEdgeRows` (75)     | 2.999 (`jmpWorst`) | 2.999      |
| `jmpWorst`             | 2.9999999999999988 | 2.9999993  |

The largest errors of the random families are in rows where `a + b` rounds (the case of the
theorem); over the rows where `a + b` is a float the largest is 0.497 (`Float`) and 0.497
(`Float32`), and the Sterbenz rows are exact. No random row comes near JMP's worst case.
-/

#guard kit64.allAdd 6000 kit64.addMid
#guard kit64.allAdd 6000 kit64.addClose
#guard kit64.allAdd 6000 kit64.addSterbenz
#guard kit64.allAdd 6000 kit64.addNeg
#guard kit64.allAdd 6000 kit64.addLoZero
#guard kit64.allAdd 6000 kit64.addSub
#guard kit64.allAdd 6000 kit64.addBig
#guard kit64.addEdgeRows.all fun (x, y) => kit64.addOk x y

#guard kit32.allAdd 6000 kit32.addMid
#guard kit32.allAdd 6000 kit32.addClose
#guard kit32.allAdd 6000 kit32.addSterbenz
#guard kit32.allAdd 6000 kit32.addNeg
#guard kit32.allAdd 6000 kit32.addLoZero
#guard kit32.allAdd 6000 kit32.addSub
#guard kit32.allAdd 6000 kit32.addBig
#guard kit32.addEdgeRows.all fun (x, y) => kit32.addOk x y

-- the rows reach both cases of the theorem and the case `|c| > |sh|`

-- the rows reach both cases of the theorem (`a + b` rounds or not) and the case `|c| > |sh|`
#guard 50 ≤ countRows 6000 kit64.addMid kit64.highRounds &&
  50 ≤ countRows 6000 kit64.addMid fun x y => !kit64.highRounds x y
#guard 2000 ≤ countRows 6000 kit64.addClose kit64.highRounds &&
  2000 ≤ countRows 6000 kit64.addClose fun x y => !kit64.highRounds x y
#guard 250 ≤ countRows 6000 kit64.addSterbenz kit64.cAboveSh
#guard 50 ≤ countRows 6000 kit32.addMid kit32.highRounds &&
  50 ≤ countRows 6000 kit32.addMid fun x y => !kit32.highRounds x y
#guard 2000 ≤ countRows 6000 kit32.addClose kit32.highRounds &&
  2000 ≤ countRows 6000 kit32.addClose fun x y => !kit32.highRounds x y
#guard 250 ≤ countRows 6000 kit32.addSterbenz kit32.cAboveSh

-- the sub-cases of the proof of `add_spec` (`Kit.addCase`) are reached: `addSterbenz` has rows with
-- `2 |th| ≤ |sh|` (5523 for `Float`), with `|sh| < 2 |th|` and no cancellation (387), and with
-- `|sh + th| < |th|` (90); `addClose` has 2985 rows where `a + b` is a float and does not cancel
#guard 100 ≤ countRows 6000 kit64.addSterbenz fun x y => kit64.addCase x y == 2
#guard 30 ≤ countRows 6000 kit64.addSterbenz fun x y => kit64.addCase x y == 3
#guard 2000 ≤ countRows 6000 kit64.addClose fun x y => kit64.addCase x y == 1
#guard 100 ≤ countRows 6000 kit32.addSterbenz fun x y => kit32.addCase x y == 2
#guard 30 ≤ countRows 6000 kit32.addSterbenz fun x y => kit32.addCase x y == 3
#guard 2000 ≤ countRows 6000 kit32.addClose fun x y => kit32.addCase x y == 1

-- `sh + th = 0` with `tl ≠ 0` (the final Fast2Sum has a zero high part): the exact result `u²/2`
#guard let (x, y) := kit64.vhZeroRow
  kit64.addCase x y == 4 && kit64.val (x.add y) == kit64.u ^ 2 / 2 && kit64.addOk x y
#guard let (x, y) := kit32.vhZeroRow
  kit32.addCase x y == 4 && kit32.val (x.add y) == kit32.u ^ 2 / 2 && kit32.addOk x y

-- `x = -y` gives exactly `0`
#guard allOk 6000 fun i => let (x, y) := kit64.addNeg i; kit64.val (x.add y) == 0
#guard allOk 6000 fun i => let (x, y) := kit32.addNeg i; kit32.val (x.add y) == 0

-- JMP's worst case: the operands are the stated values, and the error is above `2.99 u²`
#guard let (x, y) := kit64.jmpWorst; let u := kit64.u
  kit64.val x == 1 + u - u ^ 2 && kit64.q y.hi == -1 / 2 + u / 2 &&
    kit64.q y.lo == -u ^ 2 / 2 + u ^ 3 && kit64.highRounds x y
#guard let (x, y) := kit32.jmpWorst; let u := kit32.u
  kit32.val x == 1 + u - u ^ 2 && kit32.q y.hi == -1 / 2 + u / 2 &&
    kit32.q y.lo == -u ^ 2 / 2 + u ^ 3 && kit32.highRounds x y
#guard let (x, y) := kit64.jmpWorst; kit64.addOk x y && 299 / 100 < kit64.errUnitsAdd x y
#guard let (x, y) := kit32.jmpWorst; kit32.addOk x y && 299 / 100 < kit32.errUnitsAdd x y

-- the explicit `|c| > |sh|` row
#guard let (x, y) := kit64.cRow; kit64.cAboveSh x y && !kit64.highRounds x y && kit64.addOk x y
#guard let (x, y) := kit32.cRow; kit32.cAboveSh x y && !kit32.highRounds x y && kit32.addOk x y

/-- The hypothesis `3 ≤ p` of `mul_spec` and `add_spec` holds for `Float`
and `Float32`. -/
example : 3 ≤ IEEEBinary.precision Float := by
  unfold IEEEBinary.precision
  decide +kernel

example : 3 ≤ IEEEBinary.precision Float32 := by
  unfold IEEEBinary.precision
  decide +kernel

/-- `add_spec` at `Float` with the constants filled in: `u = 2⁻⁵³`, so the bound is
`5 · 2⁻¹⁰⁶ / (1 - 2⁻⁵¹)`. -/
example {x y : DoubleDouble Float} (hx : x.IsNormalized) (hy : y.IsNormalized)
    (hover : 2 * (|toReal x.hi| + |toReal y.hi|) ≤ IEEEBinary.maxFinite Float) :
    (x.add y).IsNormalized ∧ |(x.add y).eval - (x.eval + y.eval)| ≤
      5 * 2 ^ (-106 : ℤ) / (1 - 2 ^ (-51 : ℤ)) * |x.eval + y.eval| := by
  have hp : 3 ≤ IEEEBinary.precision Float := by
    unfold IEEEBinary.precision
    decide +kernel
  have h := DoubleDouble.Lemmas.add_spec hp hx hy hover
  simp only [Float64.Lemmas.unitRoundoff_eq_two_zpow] at h
  have e1 : ((2 : ℝ) ^ (-53 : ℤ)) ^ 2 = 2 ^ (-106 : ℤ) := by norm_num
  have e2 : 4 * (2 : ℝ) ^ (-53 : ℤ) = 2 ^ (-51 : ℤ) := by norm_num
  rwa [e1, e2] at h

end NumLean.Tests.DoubleDouble
