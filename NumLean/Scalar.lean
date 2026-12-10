/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.AdaptiveFloat
public import NumLean.Scalar.AdaptiveFloat.InputRange
public import NumLean.Scalar.AdaptiveFloat.Ops
public import NumLean.Scalar.AdaptiveFloat.Spec
public import NumLean.Scalar.AdaptiveFloat.Within
public import NumLean.Scalar.AdaptiveFloatLemmas
public import NumLean.Scalar.Bridge.RCLike
public import NumLean.Scalar.Complex32
public import NumLean.Scalar.Complex32.Storage
public import NumLean.Scalar.Complex64
public import NumLean.Scalar.Complex64.Storage
public import NumLean.Scalar.DoubleDouble
public import NumLean.Scalar.DoubleDouble.Spec
public import NumLean.Scalar.DoubleDoubleLemmas
public import NumLean.Scalar.Float32
public import NumLean.Scalar.Float32.Storage
public import NumLean.Scalar.Float32Lemmas
public import NumLean.Scalar.Float64
public import NumLean.Scalar.Float64.Storage
public import NumLean.Scalar.Float64Lemmas
public import NumLean.Scalar.Integers
public import NumLean.Scalar.Internal.AdaptiveFloat.Grow
public import NumLean.Scalar.Internal.AdaptiveFloat.Loops
public import NumLean.Scalar.Internal.AdaptiveFloat.Mul
public import NumLean.Scalar.Internal.AdaptiveFloat.Sign
public import NumLean.Scalar.Internal.AdaptiveFloat.Sum
public import NumLean.Scalar.Internal.DoubleDouble.Add
public import NumLean.Scalar.Internal.DoubleDouble.Mul
public import NumLean.Scalar.Internal.FastLiterals
public import NumLean.Scalar.Internal.FloatModel
public import NumLean.Scalar.Internal.HexLiteral
public import NumLean.Scalar.Model
public import NumLean.Scalar.Platform
public import NumLean.Scalar.PlatformLemmas
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.RCOpsLemmas
public import NumLean.Scalar.ROps
public import NumLean.Scalar.ROpsLemmas
public import NumLean.Scalar.Real
public import NumLean.Scalar.Real.Storage
public import NumLean.Scalar.RealLemmas
public import NumLean.Scalar.ScalarOf
public import NumLean.Scalar.ToReal
public import NumLean.Scalar.ToRealLemmas

/-!
# Scalar: scalar types and their operations

The scalar classes and the scalar types of the library. Every type and every instance is declared in a
public file; the theorems are in the `…Lemmas` files and, for the value types, in the namespace
`X.Lemmas` (`AdaptiveFloat.Lemmas.sum_spec`, `DoubleDouble.Lemmas.normalize_spec_of_exponent_le`).

* `ROps.lean`, `RCOps.lean`, `ScalarOf.lean`: the operations of a real or a complex scalar and the
  marker classes for the scalar of a space; `ToReal.lean`: the real value of a scalar; `Model.lean`:
  the model bundles `RealModelOps`/`ComplexModelOps` and their instance for every scalar.
* `Float64.lean`, `Float32.lean`, `Complex64.lean`, `Complex32.lean`: the machine scalars, their types
  and algebra instances; `Float64/Storage.lean`, …, `Complex32/Storage.lean`, `Real/Storage.lean`: the
  default tensor storage of each scalar.
* `Real.lean`, `Integers.lean`: `ℝ`, `ℂ` and the integer scalars.
* `DoubleDouble.lean` and `AdaptiveFloat.lean` (with `AdaptiveFloat/Ops.lean`, the arithmetic instances):
  the double-double numbers and the adaptive-precision floats. Their theorems: `DoubleDoubleLemmas.lean`,
  `DoubleDouble/Spec.lean` (the exactness of the operations), `AdaptiveFloatLemmas.lean`,
  `AdaptiveFloat/Spec.lean`, and the graded vocabulary `AdaptiveFloat/Within.lean`, `InputRange.lean`.
* `Bridge/RCLike.lean`: the bridge to Mathlib's `RCLike`.

The lemma files are `ROpsLemmas.lean`, `RCOpsLemmas.lean`, `ToRealLemmas.lean`, `RealLemmas.lean`,
`DoubleDoubleLemmas.lean` and `AdaptiveFloatLemmas.lean`. `Internal/` has the hexadecimal literals of the machine
scalars, the float model, the fast literals and the loops of the double-double and adaptive-float
operations.
-/

@[expose] public section
