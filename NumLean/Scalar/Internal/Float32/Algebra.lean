module

public import NumLean.Scalar.Internal.FastLiterals
public import NumLean.Scalar.Internal.Float32.Floor
public import NumLean.Scalar.Internal.FloatModel
public import NumLean.Algebra.Normed
public import NumLean.Algebra.Module
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ROps

/-! The casts, powers, scalar multiplications and the `RCOps`/`ROps` binding table of `Float32`. Internal to `Scalar/Float32.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

instance : Inv Float32 where
  inv x := 1 / x

instance : NatCast Float32 where
  natCast n := n.toFloat32

/-- Core's `Int.toFloat32` is correctly rounded for every `Int` (no wrap through `Int32`). -/
instance : IntCast Float32 where
  intCast n := n.toFloat32

/-- Correctly rounded `ℚ → Float32` (round to nearest, ties to even); see `UnpackedFloat.ofRat`.
Rounds once, directly to `binary32` (no double rounding through `Float64`). -/
def Float32.ofRat (q : ℚ) : Float32 :=
  Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.ofRat Float.Model.Format.binary32 q))

instance : NNRatCast Float32 where
  nnratCast q := Float32.ofRat q.1

instance : RatCast Float32 where
  ratCast := Float32.ofRat

instance : NatPow Float32 where
  pow x n := x ^ n.toFloat32

instance : Pow Float32 Int where
  pow x n := x ^ n.toFloat32

instance : SMul Nat Float32 where
  smul n x := n.toFloat32 * x

instance : SMul Int Float32 where
  smul n x := n.toFloat32 * x

instance : SMul Float32 Float32 where
  smul x y := x * y

instance : AddGroupOps Float32 where
  nsmul n x := n • x
  zsmul n x := n • x

instance : GroupOps Float32 where
  npow n x := x ^ n
  zpow n x := x ^ n

instance : FieldOps Float32 where
  nnqsmul q x := (q : Float32) * x
  qsmul q x := (q : Float32) * x
  -- the type's own (fast) literals, not the `NNRatCast` default
  ofScientific := OfScientific.ofScientific

instance : Star Float32 where
  star x := x

instance : RNorm Float32 Float32 where
  rnorm := Float32.abs

instance : RCOps Float32 Float32 where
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
  cexp := Float32.exp
  csin := Float32.sin
  ccos := Float32.cos
  cpow := Float32.pow
  -- the complex functions act on reals: the real functions (NaN where the real one is; the `ℝ`
  -- model gives Mathlib's values, the real part of the complex function, there)
  clog := Float32.log
  csqrt := Float32.sqrt
  ctan := Float32.tan
  csinh := Float32.sinh
  ccosh := Float32.cosh
  ctanh := Float32.tanh
  cabs := Float32.abs
  -- `Complex.arg` of a real: `π` on negatives, `0` otherwise (NaN propagates)
  carg x := if x < 0 then 3.1415927 else if x.isNaN then x else 0

instance : ROps Float32 where
  exp := Float32.exp
  sin := Float32.sin
  cos := Float32.cos
  pow := Float32.pow
  log := Float32.log
  sqrt := Float32.sqrt
  floor := NumLean.Float32.exactFloor
  ceil := NumLean.Float32.exactCeil
  round := NumLean.Float32.exactRound
  floorInt := NumLean.Float32.floorInt
  cellIndex := IEEEBinary.cellIndex _root_.Float32.toUInt64 _root_.Float32.isFinite NumLean.Float32.floorInt NumLean.Float32.two63
  -- `2⁻¹⁴⁹`
  minSubnormal := Float32.ofBits 1
  acos := Float32.acos
  asin := Float32.asin
  atan := Float32.atan
  atan2 := Float32.atan2
  -- correctly rounded binary32 value of π, bits `0x40490FDB`
  pi := 3.1415927
  tan := Float32.tan
  sinh := Float32.sinh
  cosh := Float32.cosh
  tanh := Float32.tanh
  asinh := Float32.asinh
  acosh := Float32.acosh
  atanh := Float32.atanh
  exp2 := Float32.exp2
  log2 := Float32.log2
  log10 := Float32.log10
  cbrt := Float32.cbrt
  abs := Float32.abs
  -- NaN-propagating (IEEE 754-2019 `maximum`/`minimum`); core's `Max Float32` is `maxOfLe`, which
  -- returns the first operand whenever the comparison fails, so `max NaN 1 = NaN` but `max 1 NaN = 1`
  max x y := if y.isNaN then y else if x < y then y else x
  min x y := if y.isNaN then y else if y < x then y else x
  isNaN := Float32.isNaN
  isFinite := Float32.isFinite
  isInf := Float32.isInf
  machinePrec := 1.1920929e-7

instance : Axpy Float32 Float32 := Axpy.ofSMulAdd Float32 Float32

end NumLean
