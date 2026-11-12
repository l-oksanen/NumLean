module

public import NumLean.Data.Scalars.Complex64.TensorAlgebra
public import NumLean.Data.Scalars.Complex64.HasFlatRepr
public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Data.Scalars.Float64.RealModel
public import NumLean.Data.ArrayType.ComplexTensorKernel
public import NumLean.Interfaces.ComplexModel

@[expose] public section

namespace NumLean

/-- `Complex64` over `Float64`, stored in `Buffer Complex64`. All fields are the standalone instances;
`TensorRingOps` is the one with the native `dot`/`gemv`/`gemm`
(`instTensorRingOpsBufferComplex64`). -/
instance : ComplexModelOps Float64 Complex64 (Buffer Complex64) where

end NumLean
