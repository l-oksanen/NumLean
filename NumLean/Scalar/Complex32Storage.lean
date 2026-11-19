module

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
public import NumLean.Scalar.Complex32
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Interface.Host.Internal.TensorType
public import NumLean.Interface.Host.Internal.TensorAlgebra
public import NumLean.Interface.Host.Internal.TensorScatter

/-!
# `Complex32` on host storage

The default storage of tensors of `Complex32`: packed `Buffer Complex32`
(`HasDefaultFlatRepr`), whose `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the generic
`ArrayType` instances (natively accelerated where noted). The model instance `ComplexModelOps Float32 Complex32 (Buffer Complex32)`
is declared in `Scalar/Model.lean`: it needs the tensor algebra, which needs this storage.
-/

@[expose] public section

/-! `HasDefaultFlatRepr Complex32 (Buffer Complex32)`. -/

namespace NumLean

/-- Tensors of `Complex32` are stored in packed `Buffer Complex32` (interleaved `re, im` floats,
8 bytes per element). Their `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the
generic `ArrayType` instances. -/
instance : HasDefaultFlatRepr Complex32 (Buffer Complex32) where

end NumLean
