module

public import NumLean.Scalar.Internal.Float64.HasFlatRepr
public import NumLean.Scalar.Internal.Float64.Algebra
public import NumLean.Scalar.Model
public import NumLean.Interface.Host.Internal.BufferTensorKernel

/-! `RealModelOps Float64 (Buffer Float64)`. Internal to `Scalar/Float64.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

instance : RealModelOps Float64 (Buffer Float64) where
  toAxpy := inferInstance

end NumLean
