module

public import NumLean.Scalar.Internal.Float64.Algebra
public import NumLean.Scalar.Internal.Float64.Basic
public import NumLean.Scalar.Internal.Float64.CNames
public import NumLean.Scalar.Internal.Float64.Floor
public import NumLean.Scalar.Internal.Float64.HasFlatRepr
public import NumLean.Scalar.Internal.Float64.RealModel

/-!
# `Float64`

The type is `abbrev Float64 := Float` (`Internal/Float64/Basic.lean`).

This file declares nothing; importing it gives `Float64` with all its instances.

* casts, powers, scalar multiplications, `FieldOps`, `RCOps`, `ROps` and the `Axpy` instance: `Internal/Float64/Algebra.lean`
* `exactFloor`, `exactCeil`, `exactRound`, `floorInt`: `Internal/Float64/Floor.lean`
* `HasDefaultFlatRepr Float64 (Buffer Float64)` with its tensor instances: `Internal/Float64/HasFlatRepr.lean`
* `RealModelOps Float64 (Buffer Float64)`: `Internal/Float64/RealModel.lean`
* `KernelCNames Float64`: `Internal/Float64/CNames.lean`
* `LawfulRoundingROps Float64` and the headline values `u`, `η`: `Rounding/Instances.lean`
* `IEEEBinary Float64`: `Rounding/Internal/Float64.lean`
* fast literals: `Data/Scalars/FastLiterals.lean`
-/

@[expose] public section
