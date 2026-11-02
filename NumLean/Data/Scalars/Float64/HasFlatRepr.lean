module

public import NumLean.Data.Buffer
public import NumLean.Data.Scalars.Float64.Basic
public import NumLean.Interfaces.HasFlatRepr.Basic
public import NumLean.Data.ArrayType.TensorType
public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.ArrayType.TensorScatter

@[expose] public section

namespace NumLean

/-- Tensors of `Float64` are stored in packed `Buffer Float64`. Their `TensorType`, `TensorRingOps` and
`TensorScatterAddOps` are the generic `ArrayType` instances, specialised at this storage. -/
instance : HasDefaultFlatRepr Float64 (Buffer Float64) where

end NumLean
