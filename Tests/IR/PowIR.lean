/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

/-!
# Tests of the compiled code of `x ^ n` at the float scalars

At `Float64`, `Float32`, `Complex64` and `Complex32` a power with a literal exponent `n ≤ 3` compiles to products
alone (`Float64.powNat`, …): `x ^ 2` is one multiplication, `x ^ 3` two, `x ^ 0` and `x ^ 1` none, with no call of
`pow`; `x ^ 5` calls `pow` (the floats) or loops (the complex scalars). `MonoidOps.npow` and a nonnegative `Int`
exponent take the same path.
-/

namespace NumLean.Tests.PowIR

open NumLean NumLean.CodegenCheck

@[noinline] def sq64 (x : Float64) : Float64 := x ^ 2
@[noinline] def cube64 (x : Float64) : Float64 := x ^ 3
@[noinline] def one64 (x : Float64) : Float64 := x ^ 1 + x ^ 0
@[noinline] def five64 (x : Float64) : Float64 := x ^ 5
@[noinline] def npow64 (x : Float64) : Float64 := MonoidOps.npow 2 x
@[noinline] def zpow64 (x : Float64) : Float64 := x ^ (2 : Int)
@[noinline] def sq32 (x : Float32) : Float32 := x ^ 2
@[noinline] def cube32 (x : Float32) : Float32 := x ^ 3
@[noinline] def sqC64 (z : Complex64) : Complex64 := z ^ 2
@[noinline] def sqC32 (z : Complex32) : Complex32 := z ^ 2

/-- No call of `pow`, no test of the exponent, and exactly `muls` multiplications of the type's `mul`, in the
family of `decl`. -/
meta def assertProducts (decl : Lean.Name) (mul : String) (muls : Nat) : Lean.CoreM Unit := do
  assertIRLacks decl ["Float.pow", "Float32.pow", "ElementaryCalls.pow", "case", "Nat.decEq"] (family := true) (boxed := false)
  let k ← countIn decl s!"{mul} "
  unless k == muls do
    throwError "{decl}: expected {muls} × `{mul}`, got {k}:\n{← irOfFamily decl (boxed := false)}"

/-- The same for a complex power, in `decl` alone: its `case` is the test of a shared argument (the result reuses
its cell), and the compiler leaves a specialization of `npowBinRec` beside it that nothing calls. -/
meta def assertComplexProducts (decl : Lean.Name) (mul : String) (muls : Nat) : Lean.CoreM Unit := do
  assertIRLacks decl ["npowBinRec", "Nat.decEq"]
  let k ← countIn decl s!"{mul} " (family := false)
  unless k == muls do
    throwError "{decl}: expected {muls} × `{mul}`, got {k}:\n{← irOf decl}"

run_meta do
  assertProducts ``sq64 "Float.mul" 1
  assertProducts ``cube64 "Float.mul" 2
  assertProducts ``one64 "Float.mul" 0
  assertProducts ``npow64 "Float.mul" 1
  assertProducts ``zpow64 "Float.mul" 1
  assertProducts ``sq32 "Float32.mul" 1
  assertProducts ``cube32 "Float32.mul" 2
  -- the complex product: four real multiplications
  assertComplexProducts ``sqC64 "Float.mul" 4
  assertComplexProducts ``sqC32 "Float32.mul" 4
  assertIRHas ``five64 ["ElementaryCalls.pow64"]
  assertHotPath ``sq64
  assertHotPath ``sq32

/-! Smoke tests of the values. `x ^ 2 = x * x` holds by `rfl` (`Float64.Lemmas.pow_two`), so `sqBitsAgree` cannot
fail; it runs the compiled code of both on the specials. The change of bits against libm's `pow (x, 2)` (the last
bit on about 1 in 1000 inputs, `x * x` being the correctly rounded square) is measured in
`docs/migrations/2026-12-float-powers.md`, not pinned here: it depends on the C library. -/

/-- A smoke test: `x ^ 2` and `x * x` have the same bits on a few values, signed zeros, infinities and NaN among
them. -/
def sqBitsAgree : Bool :=
  let xs : List Float64 := [0, -0.0, 1, -1, 1.5, 3.0e200, -3.0e-200, 1 / 0, -1 / 0, 0 / 0, 0.1, 7.25]
  xs.all fun x => (x ^ 2).toBits == (x * x).toBits

#guard sqBitsAgree
#guard ((0 : Float64) / 0) ^ 0 == 1
#guard (2 : Float64) ^ 10 == 1024
#guard (2 : Float32) ^ 3 == 8

end NumLean.Tests.PowIR
