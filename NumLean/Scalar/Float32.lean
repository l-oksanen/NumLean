module

public import NumLean.Scalar.Internal.Float32.Algebra
public import NumLean.Scalar.Internal.Float32.Basic
public import NumLean.Scalar.Internal.Float32.CNames
public import NumLean.Scalar.Internal.Float32.Floor
public import NumLean.Scalar.Internal.Float32.HasFlatRepr
public import NumLean.Scalar.Internal.Float32.RealModel

/-!
# `Float32`

The type is core's `Float32`; the helpers `NumLean.Float32.{unpack, pack, signBit, copySign}` are in `Internal/Float32/Basic.lean`.

This file declares nothing; importing it gives `Float32` with all its instances.

* casts, powers, scalar multiplications, `FieldOps`, `RCOps`, `ROps` and the `Axpy` instance: `Internal/Float32/Algebra.lean`
* `exactFloor`, `exactCeil`, `exactRound`, `floorInt`: `Internal/Float32/Floor.lean`
* `HasDefaultFlatRepr Float32 (Buffer Float32)` with its tensor instances: `Internal/Float32/HasFlatRepr.lean`
* `RealModelOps Float32 (Buffer Float32)`: `Internal/Float32/RealModel.lean`
* `KernelCNames Float32`: `Internal/Float32/CNames.lean`
* `LawfulRoundingROps Float32` and the headline values `u`, `η`: `Rounding/Instances.lean`
* `IEEEBinary Float32`: `Rounding/Internal/Float32.lean`
* fast literals: `Data/Scalars/FastLiterals.lean`
-/

@[expose] public section
