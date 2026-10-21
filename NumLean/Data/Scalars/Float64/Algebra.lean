module

public import NumLean.Interfaces.Algebra.RNorm
public import NumLean.Interfaces.Algebra.Axpy
public import NumLean.Interfaces.Algebra.RCLike.Basic
public import NumLean.Data.Scalars.Float64.Floor

@[expose] public section

namespace NumLean

open Float.Model in
/-- Correctly rounded conversion of a rational to the IEEE format `spec` (round to nearest, ties
to even), in core's logical float model.

`|q.num| / q.den` is one big-integer division of the model (`UnpackedFloat.div`, the same routine
core's `Float.ofScientific` uses for decimal literals with a negative exponent): the numerator is
shifted so that the quotient carries all mantissa bits, the remainder gives the round/sticky
information, and the rounding step handles subnormals. Edge cases: `0` gives `+0`; magnitudes
beyond the largest finite value give `±∞`; magnitudes below half the smallest subnormal give a
signed zero (`-0` for negative `q`). -/
def ratToUnpackedFloat (spec : Format) (q : ℚ) : UnpackedFloat :=
  if h : q.num = 0 then
    .zero .positive
  else
    UnpackedFloat.div spec
      (.finite (if q.num < 0 then .negative else .positive) q.num.natAbs 0 (Int.natAbs_pos.2 h))
      (.finite .positive q.den 0 q.den_pos)

/-- Correctly rounded `ℚ → Float` (round to nearest, ties to even); see `ratToUnpackedFloat`.
Agrees bit for bit with core's decimal literals: `((m.n : ℚ) : Float) = (m.n : Float)`. -/
def Float.ofRat (q : ℚ) : Float :=
  Float.ofModel (Float.Model.pack (ratToUnpackedFloat Float.Model.Format.binary64 q))

def ratToFloat (q : ℚ) : Float :=
  Float.ofRat q

instance : NatCast Float where
  natCast n := n.toFloat

/-- Core's `Int.toFloat` is correctly rounded for every `Int` (no wrap through `Int64`). -/
instance : IntCast Float where
  intCast n := n.toFloat

instance : NNRatCast Float where
  nnratCast q := ratToFloat q.1

instance : RatCast Float where
  ratCast := ratToFloat

instance : Inv Float where
  inv x := 1 / x

instance : NatPow Float where
  pow x n := x ^ n.toFloat

instance : Pow Float Int where
  pow x n := x ^ n.toFloat

instance : SMul Nat Float where
  smul n x := n.toFloat * x

instance : SMul Int Float where
  smul n x := n.toFloat * x

instance : SMul Float Float where
  smul x y := x * y

instance : AddGroupOps Float where
  nsmul n x := n • x
  zsmul n x := n • x

instance : GroupOps Float where
  npow n x := x ^ n
  zpow n x := x ^ n

instance : FieldOps Float where
  nnqsmul q x := (q : Float) * x
  qsmul q x := (q : Float) * x
  -- the type's own (fast) literals, not the `NNRatCast` default
  ofScientific := OfScientific.ofScientific

instance : Star Float where
  star x := x

instance : RNorm Float Float where
  rnorm := Float.abs

instance : RCOps Float Float where
  le x y := x ≤ y
  lt x y := x < y
  decLe := inferInstance
  decLt := inferInstance
  smul x y := x * y
  algebraMap x := x
  make re _ := re
  re x := x
  im _ := 0
  I := 0
  cexp := Float.exp
  csin := Float.sin
  ccos := Float.cos
  cpow := Float.pow
  machinePrec := 2.220446049250313e-16
  -- the complex functions act on reals: the real functions (NaN where the real one is; the `ℝ`
  -- model gives Mathlib's values, the real part of the complex function, there)
  clog := Float.log
  csqrt := Float.sqrt
  ctan := Float.tan
  csinh := Float.sinh
  ccosh := Float.cosh
  ctanh := Float.tanh
  cabs := Float.abs
  -- `Complex.arg` of a real: `π` on negatives, `0` otherwise (NaN propagates)
  carg x := if x < 0 then 3.141592653589793 else if x.isNaN then x else 0

instance : ROps Float where
  exp := Float.exp
  sin := Float.sin
  cos := Float.cos
  pow := Float.pow
  log := Float.log
  sqrt := Float.sqrt
  floor := NumLean.Float.exactFloor
  ceil := NumLean.Float.exactCeil
  round := NumLean.Float.exactRound
  floorInt := NumLean.Float.floorInt
  cellIndex := NumLean.Float.cellIndex
  -- `2⁻¹⁰⁷⁴`
  minSubnormal := Float.ofBits 1
  acos := Float.acos
  asin := Float.asin
  atan := Float.atan
  atan2 := Float.atan2
  -- correctly rounded binary64 value of π, bits `0x400921FB54442D18` (core has no `Float.pi`)
  pi := 3.141592653589793
  tan := Float.tan
  sinh := Float.sinh
  cosh := Float.cosh
  tanh := Float.tanh
  asinh := Float.asinh
  acosh := Float.acosh
  atanh := Float.atanh
  exp2 := Float.exp2
  log2 := Float.log2
  log10 := Float.log10
  cbrt := Float.cbrt
  abs := Float.abs
  -- NaN-propagating (IEEE 754-2019 `maximum`/`minimum`); core's `Max Float` is `maxOfLe`, which
  -- returns the first operand whenever the comparison fails, so `max NaN 1 = NaN` but `max 1 NaN = 1`
  max x y := if y.isNaN then y else if x < y then y else x
  min x y := if y.isNaN then y else if y < x then y else x
  isNaN := Float.isNaN
  isFinite := Float.isFinite
  isInf := Float.isInf

instance : Axpy Float Float where
  axpy a x y := a * x + y

end NumLean
