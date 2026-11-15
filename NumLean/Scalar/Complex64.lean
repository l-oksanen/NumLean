module

public import NumLean.Scalar.Internal.Complex64.Algebra
public import NumLean.Scalar.Internal.Complex64.Basic
public import NumLean.Scalar.Internal.Complex64.CNames
public import NumLean.Scalar.Internal.Complex64.ComplexModel
public import NumLean.Scalar.Internal.Complex64.HasFlatRepr

/-!
# `Complex64`

The type is `@[unbox] structure Complex64 where (re im : Float64)` with decimal literals (`Internal/Complex64/Basic.lean`).
This file declares nothing; importing it gives `Complex64` with its instances.

* `RCOps Float64 Complex64`, `ComplexPairOps Float64 Complex64`, `ComplexOf Float64 Complex64`, the arithmetic and `Axpy` instances: `Internal/Complex64/Algebra.lean`
* `HasDefaultFlatRepr Complex64 (Buffer Complex64)`: `Internal/Complex64/HasFlatRepr.lean`
* `ComplexModelOps Float64 Complex64 (Buffer Complex64)`: `Internal/Complex64/ComplexModel.lean`
* the native `TensorRingOps` at `Buffer Complex64`: `Interface/Host/Internal/Complex64/TensorAlgebra.lean`
* `ComplexKernelCNames Float64 Complex64`: `Internal/Complex64/CNames.lean`
* the rounding instances: `Rounding/Instances.lean`
-/

@[expose] public section
