module

public import NumLean.Data.Buffer
public import NumLean.Data.Scalars.FastLiterals
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Data.ArrayType.TensorType
public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.ArrayType.TensorScatter

/-! `HasDefaultFlatRepr Float32` with `Buffer Float32` storage and the tensor instances at it. Internal to `Scalar/Float32.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

/-- Tensors of `Float32` are stored in packed `Buffer Float32`; their tensor algebra comes from the
generic `ArrayType` instances. -/
instance : HasDefaultFlatRepr Float32 (Buffer Float32) where

end NumLean
