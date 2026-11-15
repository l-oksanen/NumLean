module

public import NumLean.Data.Buffer
public import NumLean.Scalar.Internal.Complex32.Basic
public import NumLean.Scalar.Internal.Complex32.Algebra
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Data.ArrayType.TensorType
public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.ArrayType.TensorScatter

/-! `HasDefaultFlatRepr Complex32 (Buffer Complex32)`. Internal to `Scalar/Complex32.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

/-- Tensors of `Complex32` are stored in packed `Buffer Complex32` (interleaved `re, im` floats,
8 bytes per element). Their `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the
generic `ArrayType` instances. -/
instance : HasDefaultFlatRepr Complex32 (Buffer Complex32) where

end NumLean
