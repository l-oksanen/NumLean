module

public import NumLean.Data.Scalars.Float64.HasFlatRepr
public import NumLean.Data.Scalars.Float64.Algebra
public import NumLean.Interfaces.RealModel
public import NumLean.Data.Buffer.TensorKernel

@[expose] public section

namespace NumLean

instance : RealModelOps Float64 (Buffer Float64) where
  toAxpy := inferInstance

end NumLean
