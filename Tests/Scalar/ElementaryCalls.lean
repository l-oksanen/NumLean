/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# An elementary function of a constant is the function of the C library

`run` (the group `Scalar.ElementaryCalls.run`) compares, in compiled code, the elementary functions at a literal, which the
C compiler sees, with the same functions at the same number behind a function that is not inlined: the same bits
(`NumLean/Scalar/Internal/ElementaryCalls.lean`). Without the twins of that file clang computes `cosf(0.85f)`,
`sinf(0.68f)`, `expf(6.2f)`, `tanhf(0.05f)` itself, with another last bit than glibc 2.39, and writes `x * x` for `pow(x, 2.0)`,
which differs from its `pow` for about one `x` in a thousand. The twins and the instances of `x ^ y` are core's by
definition, checked at the transparency of instances.
-/

@[expose] public section

namespace NumLean.Tests.ElementaryCalls

open NumLean NumLean.Tensor

example : (instHomogeneousPowFloatCall : HomogeneousPow Float) = instHomogeneousPowFloat := by
  with_reducible_and_instances rfl

example : (instHomogeneousPowFloat32Call : HomogeneousPow Float32) = instHomogeneousPowFloat32 := by
  with_reducible_and_instances rfl

/-- The value `x`, unknown to the compiler. -/
@[noinline] def hide {α : Type} (x : α) : α := x

/-- `f` at the literal `x`, and at the same number unknown to the compiler. -/
@[inline] def both32 (f : Float32 → Float32) (x : Float32) : UInt32 × UInt32 := ((f x).toBits, (f (hide x)).toBits)

/-- `both32` at `Float`. -/
@[inline] def both64 (f : Float → Float) (x : Float) : UInt64 × UInt64 := ((f x).toBits, (f (hide x)).toBits)

/-- The functions of `Float32` at literals. -/
@[noinline] def cases32 (_ : Unit) : List (String × UInt32 × UInt32) :=
  [ ("cos 0.85", both32 Float32.cos 0.85), ("sin 0.68", both32 Float32.sin 0.68), ("exp 6.2", both32 Float32.exp 6.2),
    ("tanh 0.05", both32 Float32.tanh 0.05), ("tan 0.7", both32 Float32.tan 0.7), ("asin 0.3", both32 Float32.asin 0.3),
    ("acos 0.3", both32 Float32.acos 0.3), ("atan 0.3", both32 Float32.atan 0.3), ("sinh 1.3", both32 Float32.sinh 1.3),
    ("cosh 1.3", both32 Float32.cosh 1.3), ("asinh 1.3", both32 Float32.asinh 1.3), ("acosh 1.3", both32 Float32.acosh 1.3),
    ("atanh 0.3", both32 Float32.atanh 0.3), ("exp2 0.3", both32 Float32.exp2 0.3), ("log 1.7", both32 Float32.log 1.7),
    ("log2 1.7", both32 Float32.log2 1.7), ("log10 1.7", both32 Float32.log10 1.7), ("cbrt 1.7", both32 Float32.cbrt 1.7),
    ("atan2 1.7 0.3", both32 (Float32.atan2 1.7) 0.3), ("pow 1.7 0.3", both32 (Float32.pow 1.7) 0.3),
    ("ROps.cos 0.85", both32 ROps.cos 0.85), ("1.7 ^ 0.3", both32 ((1.7 : Float32) ^ ·) 0.3) ]

/-- The functions of `Float` at literals. -/
@[noinline] def cases64 (_ : Unit) : List (String × UInt64 × UInt64) :=
  [ ("cos 0.85", both64 Float.cos 0.85), ("sin 0.68", both64 Float.sin 0.68), ("exp 6.2", both64 Float.exp 6.2),
    ("tanh 0.05", both64 Float.tanh 0.05), ("tan 0.7", both64 Float.tan 0.7), ("asin 0.3", both64 Float.asin 0.3),
    ("acos 0.3", both64 Float.acos 0.3), ("atan 0.3", both64 Float.atan 0.3), ("sinh 1.3", both64 Float.sinh 1.3),
    ("cosh 1.3", both64 Float.cosh 1.3), ("asinh 1.3", both64 Float.asinh 1.3), ("acosh 1.3", both64 Float.acosh 1.3),
    ("atanh 0.3", both64 Float.atanh 0.3), ("exp2 0.3", both64 Float.exp2 0.3), ("log 1.7", both64 Float.log 1.7),
    ("log2 1.7", both64 Float.log2 1.7), ("log10 1.7", both64 Float.log10 1.7), ("cbrt 1.7", both64 Float.cbrt 1.7),
    ("atan2 1.7 0.3", both64 (Float.atan2 1.7) 0.3), ("pow 1.7 0.3", both64 (Float.pow 1.7) 0.3),
    ("ROps.cos 0.85", both64 ROps.cos 0.85), ("1.7 ^ 0.3", both64 ((1.7 : Float) ^ ·) 0.3) ]

/-- A kernel that the host compiles, with a function of a constant. -/
def cosLit32 {n : Nat} (x : Float32^[n]) : Float32^[n] := Tensor.ofFnK fun i => ROps.cos (0.85 : Float32) * x[i]

/-- The number of the `x = 1.00000123e-3 i`, `i < n`, at which the square by `pow` differs from the one whose exponent the
compiler does not know, for `Float.pow x 2.0` and for `x ^ 2.0`. -/
@[noinline] def squares (n : Nat) : Nat × Nat := Id.run do
  let two := hide (2.0 : Float)
  let mut a := 0
  let mut b := 0
  for i in [0:n] do
    let x := i.toFloat * 1.00000123e-3
    let want := (Float.pow x two).toBits
    if (Float.pow x 2.0).toBits != want then a := a + 1
    if (x ^ (2.0 : Float)).toBits != want then b := b + 1
  return (a, b)

/-- **The group** (see the module documentation). -/
def run : IO Unit := do
  for (what, a, b) in cases32 () do
    unless a == b do throw <| IO.userError s!"ElementaryCalls: Float32, {what}: {a} at the literal, {b} at run time"
  for (what, a, b) in cases64 () do
    unless a == b do throw <| IO.userError s!"ElementaryCalls: Float, {what}: {a} at the literal, {b} at run time"
  let one : Float32^[8] := Tensor.replicate 1
  unless (cosLit32 one)[(3 : Fin 8)].toBits == (Float32.cos (hide 0.85)).toBits do
    throw <| IO.userError "ElementaryCalls: cos 0.85 in a kernel at Float32"
  let (a, b) := squares (hide 200000)
  unless a == 0 && b == 0 do
    throw <| IO.userError s!"ElementaryCalls: pow x 2.0 differs at {a}, x ^ 2.0 at {b} of 200000 numbers"
  IO.println "ElementaryCalls: 44 values at literals, 200000 squares by pow: the bits of the C library"

end NumLean.Tests.ElementaryCalls
