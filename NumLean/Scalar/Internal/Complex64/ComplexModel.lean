module

public import NumLean.Interface.Host.Internal.Complex64.TensorAlgebra
public import NumLean.Scalar.Internal.Complex64.HasFlatRepr
public import NumLean.Scalar.Internal.Complex64.Algebra
public import NumLean.Scalar.Internal.Float64.RealModel
public import NumLean.Interface.Host.Internal.TensorKernel
public import NumLean.Scalar.Model

/-! `ComplexModelOps Float64 Complex64 (Buffer Complex64)`. Internal to `Scalar/Complex64.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

/-- `Complex64` over `Float64`, stored in `Buffer Complex64`. All fields are the standalone instances;
`TensorRingOps` is the one with the native `dot`/`gemv`/`gemm`
(`instTensorRingOpsBufferComplex64`). -/
instance : ComplexModelOps Float64 Complex64 (Buffer Complex64) where

end NumLean
