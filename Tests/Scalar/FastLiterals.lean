/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean.Scalar.Internal.FastLiterals
public meta import NumLean.Scalar.Float64
public meta import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Complex64
public meta import NumLean.Scalar.Complex32

/-! Tests of `NumLean.Scalar.Internal.FastLiterals` and of decimal literals through `FieldOps`. -/

@[expose] public section

namespace NumLean.Tests.FastLiterals

open NumLean NumLean.FastLiterals
open scoped NNRat

/-! ### Bit-exact against core

`floatOfScientificSlow` & co. are core's code (compiled before the `csimp` lemmas). The grid covers
both sides of the fast-path bounds (`2^53`, `e = 22` for `Float`; `2^23`, `e = 10` for `Float32`),
bignum mantissas and large exponents. -/

def mantissas : List Nat :=
  [0, 1, 2, 3, 5, 7, 10, 25, 123, 999, 12345, 2^22, 2^23 - 1, 2^23, 2^23 + 1, 2^24 + 1, 2^31,
    2^52 - 1, 2^52, 2^53 - 1, 2^53, 2^53 + 1, 2^63, 2^64 + 7, 10^25 + 3]

def exponents : List Nat := [0, 1, 2, 5, 9, 10, 11, 15, 21, 22, 23, 30, 40, 300, 400]

def mismatches64 : Nat := Id.run do
  let mut bad := 0
  for m in mantissas do
    for e in exponents do
      for s in [true, false] do
        if (floatOfScientificFast m s e).toBits != (floatOfScientificSlow m s e).toBits then
          bad := bad + 1
    if (floatOfNatFast m).toBits != (floatOfNatSlow m).toBits then bad := bad + 1
  return bad

def mismatches32 : Nat := Id.run do
  let mut bad := 0
  for m in mantissas do
    for e in exponents do
      for s in [true, false] do
        if (float32OfScientificFast m s e).toBits != (float32OfScientificSlow m s e).toBits then
          bad := bad + 1
    if (float32OfNatFast m).toBits != (float32OfNatSlow m).toBits then bad := bad + 1
  return bad

#guard mismatches64 == 0
#guard mismatches32 == 0

/-! ### Literals and conversions -/

#guard (0.5 : Float) + 2.0 + (3 : Float) + (7 : Nat).toFloat == 12.5
#guard (0.5 : Float32) + 2.0 + (3 : Float32) + (7 : Nat).toFloat32 == 12.5
#guard (1e300 : Float) * 10 == 1e301
#guard ((0.5 : Complex64).re, (0.5 : Complex64).im) == (0.5, 0)
#guard ((2.25 : Complex32).re, (2.25 : Complex32).im) == (2.25, 0)

/-- A literal in generic code, instantiated at `Float` below. -/
def half {R : Type} [ROps R] : R := 0.5

#guard (half : Float) == 0.5
#guard (half : Float32) == 0.5

/-! ### Instances

The fast scalar instances agree with core's at instance transparency (no diamond); in generic
code a literal is `FieldOps.toOfScientific`, which at `Float` is the fast instance and at ℝ is
Mathlib's. -/

example : (instOfScientificFloatFast : OfScientific Float) = instOfScientificFloat := by
  with_reducible_and_instances rfl
example : (instOfScientificFloat32Fast : OfScientific Float32) = instOfScientificFloat32 := by
  with_reducible_and_instances rfl
example (n : Nat) : (instOfNatFloatFast n : OfNat Float n) = instOfNatFloat := by
  with_reducible_and_instances rfl
example : (FieldOps.toOfScientific : OfScientific Float) = instOfScientificFloatFast := rfl
example : (FieldOps.toOfScientific : OfScientific ℝ) = NNRatCast.toOfScientific := by
  with_reducible_and_instances rfl

-- Mathlib's tactics on ℝ/ℂ literals, which now elaborate through `FieldOps.toOfScientific`
example : (0.5 : ℝ) + 0.25 = 0.75 := by norm_num
example : (0.5 : ℝ) = 1 / 2 := by norm_num
example (x : ℝ) : 0.5 * x + 0.5 * x = x := by ring
example (x : ℝ) (h : 0.5 < x) : 0.25 < x := by linarith
example : (0.5 : ℂ) + 0.5 = 1 := by norm_num

/-! Rational casts and decimal literals at `ℝ` through the NumLean hierarchy are Mathlib's
(generic `[ROps R]` code gets `OfScientific R` from Mathlib's `NNRatCast.toOfScientific`), so
specs stated with literals are unaffected by the choice of path. -/

example (q : ℚ) :
    @Rat.cast ℝ (FieldOps.toRatCast (K := ℝ)) q = (q : ℝ) := rfl

example (q : ℚ≥0) :
    @NNRat.cast ℝ (FieldOps.toNNRatCast (K := ℝ)) q = (q : ℝ) := rfl

example (m : ℕ) (s : Bool) (e : ℕ) :
    @OfScientific.ofScientific ℝ
        (@NNRatCast.toOfScientific ℝ (FieldOps.toNNRatCast (K := ℝ))) m s e =
      (OfScientific.ofScientific m s e : ℝ) := rfl

/-! The instances agree with core's at instance transparency (no diamond). -/
example : (instOfScientificFloatFast : OfScientific Float) = instOfScientificFloat := by
  with_reducible_and_instances rfl
example (n : Nat) : (instOfNatFloatFast n : OfNat Float n) = instOfNatFloat := by
  with_reducible_and_instances rfl

example : (instOfScientificFloat32Fast : OfScientific Float32) = instOfScientificFloat32 := by
  with_reducible_and_instances rfl
example (n : Nat) : (instOfNatFloat32Fast n : OfNat Float32 n) = instOfNatFloat32 := by
  with_reducible_and_instances rfl

end NumLean.Tests.FastLiterals
