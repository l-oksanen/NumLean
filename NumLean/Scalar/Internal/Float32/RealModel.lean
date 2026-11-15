module

public import NumLean.Scalar.Internal.Float32.HasFlatRepr
public import NumLean.Scalar.Internal.Float32.Algebra
public import NumLean.Scalar.Model
public import NumLean.Interface.Host.Internal.BufferTensorKernel

/-! `RealModelOps Float32 (Buffer Float32)`. Internal to `Scalar/Float32.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

instance : RealModelOps Float32 (Buffer Float32) where
  toAxpy := inferInstance

end NumLean
