module

public import NumLean.Algebra.Normed
public import NumLean.Algebra.Module
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ROps
public import NumLean.Scalar.Internal.Float64.Floor
public import NumLean.Scalar.Internal.FloatModel

/-! The casts, powers, scalar multiplications and the `RCOps`/`ROps` binding table of `Float64`. Internal to `Scalar/Float64.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

/-- Correctly rounded `ℚ → Float64` (round to nearest, ties to even); see `UnpackedFloat.ofRat`.
Agrees bit for bit with core's decimal literals: `((m.n : ℚ) : Float64) = (m.n : Float64)`. -/
def Float64.ofRat (q : ℚ) : Float64 :=
  Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.ofRat Float.Model.Format.binary64 q))

instance : NatCast Float64 where
  natCast n := n.toFloat

/-- Core's `Int.toFloat` is correctly rounded for every `Int` (no wrap through `Int64`). -/
instance : IntCast Float64 where
  intCast n := n.toFloat

instance : NNRatCast Float64 where
  nnratCast q := Float64.ofRat q.1

instance : RatCast Float64 where
  ratCast := Float64.ofRat

instance : Inv Float64 where
  inv x := 1 / x

instance : NatPow Float64 where
  pow x n := x ^ n.toFloat

instance : Pow Float64 Int where
  pow x n := x ^ n.toFloat

instance : SMul Nat Float64 where
  smul n x := n.toFloat * x

instance : SMul Int Float64 where
  smul n x := n.toFloat * x

instance : SMul Float64 Float64 where
  smul x y := x * y

instance : AddGroupOps Float64 where
  nsmul n x := n • x
  zsmul n x := n • x

instance : GroupOps Float64 where
  npow n x := x ^ n
  zpow n x := x ^ n

instance : FieldOps Float64 where
  nnqsmul q x := (q : Float64) * x
  qsmul q x := (q : Float64) * x
  -- the type's own (fast) literals, not the `NNRatCast` default
  ofScientific := OfScientific.ofScientific

instance : Star Float64 where
  star x := x

instance : RNorm Float64 Float64 where
  rnorm := Float.abs

instance : RCOps Float64 Float64 where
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

instance : ROps Float64 where
  exp := Float.exp
  sin := Float.sin
  cos := Float.cos
  pow := Float.pow
  log := Float.log
  sqrt := Float.sqrt
  floor := NumLean.Float64.exactFloor
  ceil := NumLean.Float64.exactCeil
  round := NumLean.Float64.exactRound
  floorInt := NumLean.Float64.floorInt
  cellIndex := IEEEBinary.cellIndex Float.toUInt64 Float.isFinite NumLean.Float64.floorInt NumLean.Float64.two63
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
  -- NaN-propagating (IEEE 754-2019 `maximum`/`minimum`); core's `Max Float64` is `maxOfLe`, which
  -- returns the first operand whenever the comparison fails, so `max NaN 1 = NaN` but `max 1 NaN = 1`
  max x y := if y.isNaN then y else if x < y then y else x
  min x y := if y.isNaN then y else if y < x then y else x
  isNaN := Float.isNaN
  isFinite := Float.isFinite
  isInf := Float.isInf
  machinePrec := 2.220446049250313e-16

instance : Axpy Float64 Float64 := Axpy.ofSMulAdd Float64 Float64

end NumLean
