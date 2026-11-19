module

public import NumLean.Scalar.Float32
public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.BufferOps
public import NumLean.Storage.BufferOpsLemmas
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Storage.BufferBuild
public import NumLean.Storage.BufferBuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.Host.Internal.Buffer
public import NumLean.Scalar.Internal.FastLiterals
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Interface.Host.Internal.TensorType
public import NumLean.Interface.Host.Internal.TensorAlgebra
public import NumLean.Interface.Host.Internal.TensorScatter

/-!
# `Float32` on host storage

The default storage of tensors of `Float32`: packed `Buffer Float32`
(`HasDefaultFlatRepr`), whose `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the generic
`ArrayType` instances (natively accelerated where noted). The model instance `RealModelOps Float32 (Buffer Float32)`
is declared in `Scalar/Model.lean`: it needs the tensor algebra, which needs this storage.
-/

@[expose] public section

/-! `HasDefaultFlatRepr Float32` with `Buffer Float32` storage and the tensor instances at it. -/

namespace NumLean

/-- Tensors of `Float32` are stored in packed `Buffer Float32`; their tensor algebra comes from the
generic `ArrayType` instances. -/
instance : HasDefaultFlatRepr Float32 (Buffer Float32) where

end NumLean
