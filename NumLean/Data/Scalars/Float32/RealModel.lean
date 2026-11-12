module

public import NumLean.Data.Scalars.Float32.HasFlatRepr
public import NumLean.Data.Scalars.Float32.Algebra
public import NumLean.Interfaces.RealModel
public import NumLean.Data.Buffer.TensorKernel

@[expose] public section

namespace NumLean

instance : RealModelOps Float32 (Buffer Float32) where
  toAxpy := inferInstance

end NumLean
