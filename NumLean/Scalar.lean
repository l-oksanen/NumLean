module

public import NumLean.Scalar.AdaptiveFloat
public import NumLean.Scalar.AdaptiveFloat.InputRange
public import NumLean.Scalar.AdaptiveFloat.Instances
public import NumLean.Scalar.AdaptiveFloat.Within
public import NumLean.Scalar.AdaptiveFloatLemmas
public import NumLean.Scalar.AdaptiveFloatSpec
public import NumLean.Scalar.Bridge.RCLike
public import NumLean.Scalar.Complex32
public import NumLean.Scalar.Complex64
public import NumLean.Scalar.DoubleDouble
public import NumLean.Scalar.DoubleDoubleLemmas
public import NumLean.Scalar.DoubleDoubleSpec
public import NumLean.Scalar.Float32
public import NumLean.Scalar.Float64
public import NumLean.Scalar.Integers
public import NumLean.Scalar.Internal.AdaptiveFloat.Grow
public import NumLean.Scalar.Internal.AdaptiveFloat.Loops
public import NumLean.Scalar.Internal.AdaptiveFloat.Mul
public import NumLean.Scalar.Internal.AdaptiveFloat.Sign
public import NumLean.Scalar.Internal.AdaptiveFloat.Sum
public import NumLean.Scalar.Internal.Complex32.Algebra
public import NumLean.Scalar.Internal.Complex32.Basic
public import NumLean.Scalar.Internal.Complex32.CNames
public import NumLean.Scalar.Internal.Complex32.ComplexModel
public import NumLean.Scalar.Internal.Complex32.HasFlatRepr
public import NumLean.Scalar.Internal.Complex64.Algebra
public import NumLean.Scalar.Internal.Complex64.Basic
public import NumLean.Scalar.Internal.Complex64.CNames
public import NumLean.Scalar.Internal.Complex64.ComplexModel
public import NumLean.Scalar.Internal.Complex64.HasFlatRepr
public import NumLean.Scalar.Internal.DoubleDouble.Add
public import NumLean.Scalar.Internal.DoubleDouble.Mul
public import NumLean.Scalar.Internal.FastLiterals
public import NumLean.Scalar.Internal.Float32.Algebra
public import NumLean.Scalar.Internal.Float32.Basic
public import NumLean.Scalar.Internal.Float32.CNames
public import NumLean.Scalar.Internal.Float32.Floor
public import NumLean.Scalar.Internal.Float32.HasFlatRepr
public import NumLean.Scalar.Internal.Float32.RealModel
public import NumLean.Scalar.Internal.Float64.Algebra
public import NumLean.Scalar.Internal.Float64.Basic
public import NumLean.Scalar.Internal.Float64.CNames
public import NumLean.Scalar.Internal.Float64.Floor
public import NumLean.Scalar.Internal.Float64.HasFlatRepr
public import NumLean.Scalar.Internal.Float64.RealModel
public import NumLean.Scalar.Internal.FloatModel
public import NumLean.Scalar.Internal.Real.HasFlatRepr
public import NumLean.Scalar.Internal.Real.RealModel
public import NumLean.Scalar.Model
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.RCOpsLemmas
public import NumLean.Scalar.ROps
public import NumLean.Scalar.ROpsLemmas
public import NumLean.Scalar.Real
public import NumLean.Scalar.RealLemmas
public import NumLean.Scalar.ScalarOf
public import NumLean.Scalar.ToReal

/-!
# Scalar: scalar types and their operations

The scalar classes and the scalar types of the library.

* `ROps.lean`, `RCOps.lean`, `ScalarOf.lean`: the operations of a real or a complex scalar and the
  marker classes for the scalar of a space; `ToReal.lean`: the real value of a scalar; `Model.lean`:
  the model bundles.
* `Float64.lean`, `Float32.lean`, `Complex64.lean`, `Complex32.lean`: the machine scalars with their
  instances (the types are in `Internal/`).
* `Real.lean`, `Integers.lean`: `ℝ`, `ℂ` and the integer scalars.
* `DoubleDouble.lean`, `AdaptiveFloat.lean` (with `AdaptiveFloat/`): the double-double numbers and the
  adaptive-precision floats, each with its `Lemmas` and `Spec` files.
* `Bridge/RCLike.lean`: the bridge to Mathlib's `RCLike`.

The lemma files are `ROpsLemmas.lean`, `RCOpsLemmas.lean`, `RealLemmas.lean`,
`DoubleDoubleLemmas.lean` and `AdaptiveFloatLemmas.lean`. `Internal/` has the definitions of the machine
scalars (`Float64/`, `Float32/`, `Complex64/`, `Complex32/`, `Real/`), the fast literals and the loops of
the double-double and adaptive-float operations.
-/

@[expose] public section
