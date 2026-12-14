/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Float64
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ScalarOf
public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# `Complex64`

The type `@[unbox] structure Complex64 where (re im : Float64)` with decimal literals, and the
instances `RCOps Float64 Complex64`, `ComplexPairOps Float64 Complex64`, `ComplexOf Float64 Complex64`,
the arithmetic and `Axpy`.

Elsewhere:
* `HasDefaultFlatRepr Complex64 (Buffer Complex64)`: `Scalar/Complex64/Storage.lean`;
* `ComplexModelOps Float64 Complex64 (Buffer Complex64)`: `Kernel/Host/Model.lean`;
* `TensorRingOps` at `Buffer Complex64`: `Interface/Host/Float.lean` (the generic loops; the code
  that runs is the dispatch over the compiled kernels, `Kernel/Host/Complex/Auto.lean`);
* the rounding instances: `Rounding/ScalarInstances.lean` (the scalar), `Rounding/Instances.lean` (its tensors).
-/

@[expose] public section

/-! The type `Complex64`, its literals, `ToString` and `Repr`. -/

namespace NumLean

@[unbox]
structure Complex64 where
  (re im : Float64)

/-- Decimal literals: the real part is the `Float64` literal (fast, see
`NumLean.Scalar.Internal.FastLiterals`), the imaginary part zero. This replaces Mathlib's
`NNRatCast.toOfScientific` path (a `Rat` built with a gcd, then `Float64.ofRat`), so it is not
definitionally equal to it. The rounding laws of `Complex64` are in `Rounding/ScalarInstances.lean`
(`LawfulRoundingRCOps`) and `Rounding/Instances.lean`
(`LawfulRoundingComplexTensorRingOps`). -/
instance (priority := high) instOfScientificComplex64 : OfScientific Complex64 :=
  ⟨fun m s e => ⟨OfScientific.ofScientific m s e, 0⟩⟩

/-- `(re, im)`, the same format as `CLComplex32` of NumLeanOpenCL. -/
instance : ToString Complex64 := ⟨fun z => s!"({z.re}, {z.im})"⟩

instance : Repr Complex64 where
  reprPrec z _ := "⟨" ++ repr z.re ++ ", " ++ repr z.im ++ "⟩"

end NumLean

/-! The arithmetic, `RCOps Float64 Complex64` and the other scalar instances of `Complex64`. -/

namespace NumLean

namespace Complex64

/-- Modulus by a scaled hypot: `m * sqrt (1 + (s / m) ^ 2)` with `m = max |re| |im|` and
`s = min |re| |im|`, so nothing overflows or underflows before the result does
(`abs ⟨3, 4⟩ = 5` exactly). As C `hypot`: `∞` if a part is infinite (even if the other is NaN),
otherwise NaN if a part is NaN; `0` at `0`. -/
protected def abs (z : Complex64) : Float64 :=
  let a := z.re.abs
  let b := z.im.abs
  if a.isInf || b.isInf then Float.inf
  else if a.isNaN || b.isNaN then a + b
  else
    let m := if a < b then b else a
    let s := if a < b then a else b
    if m == 0 then 0
    else
      let r := s / m
      m * Float.sqrt (1 + r ^ 2)

/-- Principal argument `atan2 im re`, in `[-π, π]`; the sign of a zero imaginary part selects the
side of the branch cut (`arg ⟨-1, 0⟩ = π`, `arg ⟨-1, -0⟩ = -π`). -/
protected def arg (z : Complex64) : Float64 :=
  Float.atan2 z.im z.re

/-- Principal logarithm `⟨log (abs z), arg z⟩`. -/
protected def log (z : Complex64) : Complex64 :=
  ⟨Float.log z.abs, z.arg⟩

protected def exp (z : Complex64) : Complex64 :=
  let r := Float.exp z.re
  ⟨r * Float.cos z.im, r * Float.sin z.im⟩

protected def sin (z : Complex64) : Complex64 :=
  ⟨Float.sin z.re * Float.cosh z.im,
    Float.cos z.re * Float.sinh z.im⟩

protected def cos (z : Complex64) : Complex64 :=
  ⟨Float.cos z.re * Float.cosh z.im,
    -(Float.sin z.re * Float.sinh z.im)⟩

/-- Principal square root (Kahan): `t = sqrt ((|re| + abs z) / 2)`; for `re ≥ 0` the result is
`⟨t, im / (2 t)⟩`, for `re < 0` it is `⟨|im| / (2 t), ±t⟩` with the sign of `im`, so the real part
of the root of a negative real is exactly `0` and no cancellation occurs. `sqrt ⟨x, ±∞⟩ = ⟨∞, ±∞⟩`,
`sqrt ⟨±0, y⟩ = ⟨0, y⟩` for `y = ±0`. -/
protected def sqrt (z : Complex64) : Complex64 :=
  let x := z.re
  let y := z.im
  if y.isInf then ⟨Float.inf, y⟩
  else if x == 0 && y == 0 then ⟨0, y⟩
  else
    let t := Float.sqrt (x.abs * 0.5 + z.abs * 0.5)
    if Float64.signBit x then ⟨y.abs / (2 * t), Float64.copySign t y⟩
    else ⟨t, y / (2 * t)⟩

protected def sinh (z : Complex64) : Complex64 :=
  ⟨Float.sinh z.re * Float.cos z.im, Float.cosh z.re * Float.sin z.im⟩

protected def cosh (z : Complex64) : Complex64 :=
  ⟨Float.cosh z.re * Float.cos z.im, Float.sinh z.re * Float.sin z.im⟩

/-- `tan (x + iy) = (sin x cos x + i sinh y cosh y) / (cos² x + sinh² y)`: the denominator
`|cos z|²` is a sum of squares (no cancellation near the poles, unlike `cos 2x + cosh 2y`). For
`|y| > 20` the imaginary part is `±1` to working precision and the real part is
`4 sin x cos x e^(-2|y|)`, which avoids `sinh² y` overflowing. -/
protected def tan (z : Complex64) : Complex64 :=
  let x := z.re
  let y := z.im
  let sx := Float.sin x
  let cx := Float.cos x
  if y.abs > 20 then
    ⟨4 * sx * cx * Float.exp (-2 * y.abs), Float64.copySign 1 y⟩
  else
    let sy := Float.sinh y
    let cy := Float.cosh y
    let d := cx ^ 2 + sy ^ 2
    ⟨sx * cx / d, sy * cy / d⟩

/-- `tanh (x + iy) = (sinh x cosh x + i sin y cos y) / (sinh² x + cos² y)`, and for `|x| > 20`
`⟨±1, 4 sin y cos y e^(-2|x|)⟩` (no overflow: `tanh ⟨1e3, 0⟩ = 1`). Mirror image of `tan`. -/
protected def tanh (z : Complex64) : Complex64 :=
  let x := z.re
  let y := z.im
  let sy := Float.sin y
  let cy := Float.cos y
  if x.abs > 20 then
    ⟨Float64.copySign 1 x, 4 * sy * cy * Float.exp (-2 * x.abs)⟩
  else
    let sx := Float.sinh x
    let cx := Float.cosh x
    let d := sx ^ 2 + cy ^ 2
    ⟨sx * cx / d, sy * cy / d⟩

/-- `z ^ w = exp (w * log z)` through the principal `log`, and at `z = 0` Mathlib's convention
`0 ^ w = if w = 0 then 1 else 0` (`Complex.cpow`; so `0 ^ w = 0` also for `re w < 0`, where C's
`cpow` gives `∞`). `-0` counts as `0`. -/
protected def pow (z w : Complex64) : Complex64 :=
  if z.re == 0 && z.im == 0 then
    if w.re == 0 && w.im == 0 then ⟨1, 0⟩ else ⟨0, 0⟩
  else
    let l := z.log
    Complex64.exp ⟨w.re * l.re - w.im * l.im, w.re * l.im + w.im * l.re⟩

end Complex64

instance : NatCast Complex64 where
  natCast n := ⟨n.toFloat, 0⟩

instance : IntCast Complex64 where
  intCast n := ⟨n.toFloat, 0⟩

instance : NNRatCast Complex64 where
  nnratCast q := ⟨(q : Float64), 0⟩

instance : RatCast Complex64 where
  ratCast q := ⟨(q : Float64), 0⟩

instance : Add Complex64 where
  add := fun ⟨x, y⟩ ⟨x', y'⟩ => ⟨x + x', y + y'⟩

instance : Sub Complex64 where
  sub := fun ⟨x, y⟩ ⟨x', y'⟩ => ⟨x - x', y - y'⟩

instance : Neg Complex64 where
  neg := fun ⟨x, y⟩ => ⟨-x, -y⟩

instance : Zero Complex64 where
  zero := ⟨0, 0⟩

instance : Inhabited Complex64 := ⟨0⟩

instance : One Complex64 where
  one := ⟨1, 0⟩

instance : Mul Complex64 where
  mul := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨a * c - b * d, a * d + b * c⟩

instance : Inv Complex64 where
  inv := fun ⟨a, b⟩ =>
    let denom := a ^ 2 + b ^ 2
    ⟨a / denom, -b / denom⟩

instance : Div Complex64 where
  div z w := z * w⁻¹

instance : Star Complex64 where
  star := fun ⟨a, b⟩ => ⟨a, -b⟩

instance : BEq Complex64 where
  beq x y := x.re == y.re && x.im == y.im

/-- `z ^ n`: products for `n ≤ 3` (`z ^ 2` is `z * z`) and binary powering (`npowBinRec`) above. Inlined: at a
literal `n` the compiled code is the products alone, so write `z ^ 2`, not `z * z`. -/
@[inline] def Complex64.powNat (z : Complex64) (n : Nat) : Complex64 :=
  match n with
  | 0 => 1
  | 1 => z
  | 2 => z * z
  | 3 => z * z * z
  | n => npowBinRec n z

instance : NatPow Complex64 where
  pow := Complex64.powNat

instance : Pow Complex64 Int where
  pow z k := zpowRec (fun n w => Complex64.powNat w n) k z

instance : SMul Nat Complex64 where
  smul n z := ⟨n • z.re, n • z.im⟩

instance : SMul Int Complex64 where
  smul n z := ⟨n • z.re, n • z.im⟩

instance : SMul Float64 Complex64 where
  smul r z := ⟨r * z.re, r * z.im⟩

instance : AddGroupOps Complex64 where
  nsmul n z := n • z
  zsmul n z := n • z

instance : GroupOps Complex64 where
  npow n z := z ^ n
  zpow n z := z ^ n

instance : FieldOps Complex64 where
  nnqsmul q z := (q : Complex64) * z
  qsmul q z := (q : Complex64) * z
  -- the type's own (fast) literals, not the `NNRatCast` default
  ofScientific := OfScientific.ofScientific

instance : RNorm Complex64 Float64 where
  rnormSq z := z.re * z.re + z.im * z.im
  rnorm := Complex64.abs

instance : RCOps Float64 Complex64 where
  le z w := z.re ≤ w.re ∧ z.im == w.im
  lt z w := z.re < w.re ∧ z.im == w.im
  decLe := inferInstance
  decLt := inferInstance
  smul r z := r • z
  algebraMap r := ⟨r, 0⟩
  make re im := ⟨re, im⟩
  re := Complex64.re
  im := Complex64.im
  I := ⟨0, 1⟩
  cexp := Complex64.exp
  csin := Complex64.sin
  ccos := Complex64.cos
  cpow := Complex64.pow
  clog := Complex64.log
  csqrt := Complex64.sqrt
  ctan := Complex64.tan
  csinh := Complex64.sinh
  ccosh := Complex64.cosh
  ctanh := Complex64.tanh
  cabs := Complex64.abs
  carg := Complex64.arg

instance : ComplexPairOps Float64 Complex64 where

instance : ComplexOf Float64 Complex64 where

instance : Axpy Complex64 Complex64 := Axpy.ofSMulAdd Complex64 Complex64

/-- Real axpy on the components: `a • x + y` without going through `algebraMap a : Complex64`. -/
instance : Axpy Float64 Complex64 where
  axpy a x y := ⟨a * x.re + y.re, a * x.im + y.im⟩

/-- The real inner product on `ℝ²`: `re (star a * b)`. -/
instance : Inner Float64 Complex64 where
  inner a b := a.re * b.re + a.im * b.im

end NumLean
