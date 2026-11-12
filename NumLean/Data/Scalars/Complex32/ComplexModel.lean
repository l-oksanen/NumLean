module

public import NumLean.Data.Scalars.Complex32.HasFlatRepr
public import NumLean.Data.Scalars.Complex32.Algebra
public import NumLean.Data.Scalars.Float32.RealModel
public import NumLean.Data.ArrayType.ComplexTensorKernel
public import NumLean.Interfaces.ComplexModel

@[expose] public section

namespace NumLean

/-- `Complex32` over `Float32`, stored in `Buffer Complex32`. All fields are the standalone
instances. -/
instance : ComplexModelOps Float32 Complex32 (Buffer Complex32) where

end NumLean
