module

public import NumLean.Data.Buffer
public import NumLean.Data.Scalars.Float32.Basic
public import NumLean.Interfaces.HasFlatRepr.Basic
public import NumLean.Data.ArrayType.TensorType
public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.ArrayType.TensorScatter

@[expose] public section

namespace NumLean

/-- Tensors of `Float32` are stored in packed `Buffer Float32`; their tensor algebra comes from the
generic `ArrayType` instances. -/
instance : HasDefaultFlatRepr Float32 (Buffer Float32) where

end NumLean
