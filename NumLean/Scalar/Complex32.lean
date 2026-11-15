module

public import NumLean.Scalar.Internal.Complex32.Algebra
public import NumLean.Scalar.Internal.Complex32.Basic
public import NumLean.Scalar.Internal.Complex32.CNames
public import NumLean.Scalar.Internal.Complex32.ComplexModel
public import NumLean.Scalar.Internal.Complex32.HasFlatRepr

/-!
# `Complex32`

The type is `@[unbox] structure Complex32 where (re im : Float32)` with decimal literals (`Internal/Complex32/Basic.lean`).
This file declares nothing; importing it gives `Complex32` with its instances.

* `RCOps Float32 Complex32`, `ComplexPairOps Float32 Complex32`, `ComplexOf Float32 Complex32`, the arithmetic and `Axpy` instances: `Internal/Complex32/Algebra.lean`
* `HasDefaultFlatRepr Complex32 (Buffer Complex32)`: `Internal/Complex32/HasFlatRepr.lean`
* `ComplexModelOps Float32 Complex32 (Buffer Complex32)`: `Internal/Complex32/ComplexModel.lean`
* `ComplexKernelCNames Float32 Complex32`: `Internal/Complex32/CNames.lean`
* the rounding instances: `Rounding/Instances.lean`
-/

@[expose] public section
