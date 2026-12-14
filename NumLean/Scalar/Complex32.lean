/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Float
public import NumLean.Scalar.Internal.FastLiterals
public import NumLean.Scalar.Float32
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ScalarOf
public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# `Complex32`

The type `@[unbox] structure Complex32 where (re im : Float32)` with decimal literals, and the
instances `RCOps Float32 Complex32`, `ComplexPairOps Float32 Complex32`, `ComplexOf Float32 Complex32`,
the arithmetic and `Axpy`.

Elsewhere:
* `HasDefaultFlatRepr Complex32 (Buffer Complex32)`: `Scalar/Complex32/Storage.lean`;
* `ComplexModelOps Float32 Complex32 (Buffer Complex32)`: `Kernel/Host/Model.lean`;
* `TensorRingOps` at `Buffer Complex32`: `Interface/Host/Float.lean` (the generic loops; the code
  that runs is the dispatch over the compiled kernels, `Kernel/Host/Complex/Auto.lean`);
* the rounding instances: `Rounding/ScalarInstances.lean` (the scalar), `Rounding/Instances.lean` (its tensors).
-/

@[expose] public section

/-! The type `Complex32`, its literals, `ToString` and `Repr`. -/

namespace NumLean

@[unbox]
structure Complex32 where
  (re im : Float32)

attribute [ext] Complex32

/-- Decimal literals: the real part is the `Float32` literal (fast, see
`NumLean.Scalar.Internal.FastLiterals`), the imaginary part zero. This replaces Mathlib's
`NNRatCast.toOfScientific` path (a `Rat` built with a gcd, then `Float64.ofRat`), so it is not
definitionally equal to it. The rounding laws of `Complex32` are in `Rounding/ScalarInstances.lean`
(`LawfulRoundingRCOps`) and `Rounding/Instances.lean`
(`LawfulRoundingComplexTensorRingOps`). -/
instance (priority := high) instOfScientificComplex32 : OfScientific Complex32 :=
  ⟨fun m s e => ⟨OfScientific.ofScientific m s e, 0⟩⟩

/-- `(re, im)`, the same format as `CLComplex32` of NumLeanOpenCL. -/
instance : ToString Complex32 := ⟨fun z => s!"({z.re}, {z.im})"⟩

instance : Repr Complex32 where
  reprPrec z _ := "⟨" ++ repr z.re ++ ", " ++ repr z.im ++ "⟩"

end NumLean

/-! The arithmetic, `RCOps Float32 Complex32` and the other scalar instances of `Complex32`. -/

namespace NumLean

namespace Complex32

/-- Modulus by a scaled hypot: `m * sqrt (1 + (s / m) ^ 2)` with `m = max |re| |im|` and
`s = min |re| |im|`, so nothing overflows or underflows before the result does
(`abs ⟨3, 4⟩ = 5` exactly). As C `hypot`: `∞` if a part is infinite (even if the other is NaN),
otherwise NaN if a part is NaN; `0` at `0`. -/
protected def abs (z : Complex32) : Float32 :=
  let a := z.re.abs
  let b := z.im.abs
  if a.isInf || b.isInf then Float32.inf
  else if a.isNaN || b.isNaN then a + b
  else
    let m := if a < b then b else a
    let s := if a < b then a else b
    if m == 0 then 0
    else
      let r := s / m
      m * Float32.sqrt (1 + r ^ 2)

/-- Principal argument `atan2 im re`, in `[-π, π]`; the sign of a zero imaginary part selects the
side of the branch cut (`arg ⟨-1, 0⟩ = π`, `arg ⟨-1, -0⟩ = -π`). -/
protected def arg (z : Complex32) : Float32 :=
  Float32.atan2 z.im z.re

/-- Principal logarithm `⟨log (abs z), arg z⟩`. -/
protected def log (z : Complex32) : Complex32 :=
  ⟨Float32.log z.abs, z.arg⟩

protected def exp (z : Complex32) : Complex32 :=
  let r := Float32.exp z.re
  ⟨r * Float32.cos z.im, r * Float32.sin z.im⟩

protected def sin (z : Complex32) : Complex32 :=
  ⟨Float32.sin z.re * Float32.cosh z.im,
    Float32.cos z.re * Float32.sinh z.im⟩

protected def cos (z : Complex32) : Complex32 :=
  ⟨Float32.cos z.re * Float32.cosh z.im,
    -(Float32.sin z.re * Float32.sinh z.im)⟩

/-- Principal square root (Kahan): `t = sqrt ((|re| + abs z) / 2)`; for `re ≥ 0` the result is
`⟨t, im / (2 t)⟩`, for `re < 0` it is `⟨|im| / (2 t), ±t⟩` with the sign of `im`, so the real part
of the root of a negative real is exactly `0` and no cancellation occurs. `sqrt ⟨x, ±∞⟩ = ⟨∞, ±∞⟩`,
`sqrt ⟨±0, y⟩ = ⟨0, y⟩` for `y = ±0`. -/
protected def sqrt (z : Complex32) : Complex32 :=
  let x := z.re
  let y := z.im
  if y.isInf then ⟨Float32.inf, y⟩
  else if x == 0 && y == 0 then ⟨0, y⟩
  else
    let t := Float32.sqrt (x.abs * 0.5 + z.abs * 0.5)
    if Float32.signBit x then ⟨y.abs / (2 * t), Float32.copySign t y⟩
    else ⟨t, y / (2 * t)⟩

protected def sinh (z : Complex32) : Complex32 :=
  ⟨Float32.sinh z.re * Float32.cos z.im, Float32.cosh z.re * Float32.sin z.im⟩

protected def cosh (z : Complex32) : Complex32 :=
  ⟨Float32.cosh z.re * Float32.cos z.im, Float32.sinh z.re * Float32.sin z.im⟩

/-- `tan (x + iy) = (sin x cos x + i sinh y cosh y) / (cos² x + sinh² y)`: the denominator
`|cos z|²` is a sum of squares (no cancellation near the poles, unlike `cos 2x + cosh 2y`). For
`|y| > 10` the imaginary part is `±1` to working precision and the real part is
`4 sin x cos x e^(-2|y|)`, which avoids `sinh² y` overflowing. -/
protected def tan (z : Complex32) : Complex32 :=
  let x := z.re
  let y := z.im
  let sx := Float32.sin x
  let cx := Float32.cos x
  if y.abs > 10 then
    ⟨4 * sx * cx * Float32.exp (-2 * y.abs), Float32.copySign 1 y⟩
  else
    let sy := Float32.sinh y
    let cy := Float32.cosh y
    let d := cx ^ 2 + sy ^ 2
    ⟨sx * cx / d, sy * cy / d⟩

/-- `tanh (x + iy) = (sinh x cosh x + i sin y cos y) / (sinh² x + cos² y)`, and for `|x| > 10`
`⟨±1, 4 sin y cos y e^(-2|x|)⟩` (no overflow: `tanh ⟨1e3, 0⟩ = 1`). Mirror image of `tan`. -/
protected def tanh (z : Complex32) : Complex32 :=
  let x := z.re
  let y := z.im
  let sy := Float32.sin y
  let cy := Float32.cos y
  if x.abs > 10 then
    ⟨Float32.copySign 1 x, 4 * sy * cy * Float32.exp (-2 * x.abs)⟩
  else
    let sx := Float32.sinh x
    let cx := Float32.cosh x
    let d := sx ^ 2 + cy ^ 2
    ⟨sx * cx / d, sy * cy / d⟩

/-- `z ^ w = exp (w * log z)` through the principal `log`, and at `z = 0` Mathlib's convention
`0 ^ w = if w = 0 then 1 else 0` (`Complex.cpow`; so `0 ^ w = 0` also for `re w < 0`, where C's
`cpow` gives `∞`). `-0` counts as `0`. -/
protected def pow (z w : Complex32) : Complex32 :=
  if z.re == 0 && z.im == 0 then
    if w.re == 0 && w.im == 0 then ⟨1, 0⟩ else ⟨0, 0⟩
  else
    let l := z.log
    Complex32.exp ⟨w.re * l.re - w.im * l.im, w.re * l.im + w.im * l.re⟩

end Complex32

instance : NatCast Complex32 where
  natCast n := ⟨n.toFloat32, 0⟩

instance : IntCast Complex32 where
  intCast n := ⟨n.toFloat32, 0⟩

instance : NNRatCast Complex32 where
  nnratCast q := ⟨(q : Float32), 0⟩

instance : RatCast Complex32 where
  ratCast q := ⟨(q : Float32), 0⟩

instance : Add Complex32 where
  add := fun ⟨x, y⟩ ⟨x', y'⟩ => ⟨x + x', y + y'⟩

instance : Sub Complex32 where
  sub := fun ⟨x, y⟩ ⟨x', y'⟩ => ⟨x - x', y - y'⟩

instance : Neg Complex32 where
  neg := fun ⟨x, y⟩ => ⟨-x, -y⟩

instance : Zero Complex32 where
  zero := ⟨0, 0⟩

instance : Inhabited Complex32 := ⟨0⟩

instance : One Complex32 where
  one := ⟨1, 0⟩

instance : Mul Complex32 where
  mul := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨a * c - b * d, a * d + b * c⟩

instance : Inv Complex32 where
  inv := fun ⟨a, b⟩ =>
    let denom := a ^ 2 + b ^ 2
    ⟨a / denom, -b / denom⟩

instance : Div Complex32 where
  div z w := z * w⁻¹

instance : Star Complex32 where
  star := fun ⟨a, b⟩ => ⟨a, -b⟩

instance : BEq Complex32 where
  beq x y := x.re == y.re && x.im == y.im

/-- `z ^ n`: products for `n ≤ 3` (`z ^ 2` is `z * z`) and binary powering (`npowBinRec`) above. Inlined: at a
literal `n` the compiled code is the products alone, so write `z ^ 2`, not `z * z`. -/
@[inline] def Complex32.powNat (z : Complex32) (n : Nat) : Complex32 :=
  match n with
  | 0 => 1
  | 1 => z
  | 2 => z * z
  | 3 => z * z * z
  | n => npowBinRec n z

instance : NatPow Complex32 where
  pow := Complex32.powNat

instance : Pow Complex32 Int where
  pow z k := zpowRec (fun n w => Complex32.powNat w n) k z

instance : SMul Nat Complex32 where
  smul n z := ⟨n • z.re, n • z.im⟩

instance : SMul Int Complex32 where
  smul n z := ⟨n • z.re, n • z.im⟩

instance : SMul Float32 Complex32 where
  smul r z := ⟨r * z.re, r * z.im⟩

instance : AddGroupOps Complex32 where
  nsmul n z := n • z
  zsmul n z := n • z

instance : GroupOps Complex32 where
  npow n z := z ^ n
  zpow n z := z ^ n

instance : FieldOps Complex32 where
  nnqsmul q z := (q : Complex32) * z
  qsmul q z := (q : Complex32) * z
  -- the type's own (fast) literals, not the `NNRatCast` default
  ofScientific := OfScientific.ofScientific

instance : RNorm Complex32 Float32 where
  rnormSq z := z.re * z.re + z.im * z.im
  rnorm := Complex32.abs

instance : RCOps Float32 Complex32 where
  le x y := x.re ≤ y.re ∧ x.im == y.im
  lt x y := x.re < y.re ∧ x.im == y.im
  decLe := inferInstance
  decLt := inferInstance
  smul r z := r • z
  algebraMap r := ⟨r, 0⟩
  make re im := ⟨re, im⟩
  re := Complex32.re
  im := Complex32.im
  I := ⟨0, 1⟩
  cexp := Complex32.exp
  csin := Complex32.sin
  ccos := Complex32.cos
  cpow := Complex32.pow
  clog := Complex32.log
  csqrt := Complex32.sqrt
  ctan := Complex32.tan
  csinh := Complex32.sinh
  ccosh := Complex32.cosh
  ctanh := Complex32.tanh
  cabs := Complex32.abs
  carg := Complex32.arg

instance : ComplexPairOps Float32 Complex32 where

instance : ComplexOf Float32 Complex32 where

instance : Axpy Complex32 Complex32 := Axpy.ofSMulAdd Complex32 Complex32

/-- Real axpy on the components: `a • x + y` without going through `algebraMap a : Complex32`. -/
instance : Axpy Float32 Complex32 where
  axpy a x y := ⟨a * x.re + y.re, a * x.im + y.im⟩

/-- The real inner product on `ℝ²`: `re (star a * b)`. -/
instance : Inner Float32 Complex32 where
  inner a b := a.re * b.re + a.im * b.im

end NumLean
