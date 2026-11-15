module

public import NumLean.Scalar.Internal.Complex32.HasFlatRepr
public import NumLean.Scalar.Internal.Complex32.Algebra
public import NumLean.Scalar.Internal.Float32.RealModel
public import NumLean.Interface.Host.Internal.TensorKernel
public import NumLean.Scalar.Model

/-! `ComplexModelOps Float32 Complex32 (Buffer Complex32)`. Internal to `Scalar/Complex32.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

/-- `Complex32` over `Float32`, stored in `Buffer Complex32`. All fields are the standalone
instances. -/
instance : ComplexModelOps Float32 Complex32 (Buffer Complex32) where

end NumLean
