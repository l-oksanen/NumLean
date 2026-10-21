module

public import NumLean.Data.Buffer
public import NumLean.Data.Scalars.Float64.Basic
public import NumLean.Interfaces.HasFlatRepr.Basic
public import NumLean.Data.ArrayType.TensorType
public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.ArrayType.TensorScatter

@[expose] public section

namespace NumLean

/-- Tensors of `Float` are stored in packed `Buffer Float`. Their `TensorType`, `TensorRingOps` and
`TensorScatterAddOps` are the generic `ArrayType` instances, specialised at this storage. -/
instance : HasDefaultFlatRepr Float (Buffer Float) where

end NumLean
