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
public import NumLean.Scalar.Internal.Complex32.Basic
public import NumLean.Scalar.Internal.Complex32.Algebra
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Interface.Host.Internal.TensorType
public import NumLean.Interface.Host.Internal.TensorAlgebra
public import NumLean.Interface.Host.Internal.TensorScatter

/-! `HasDefaultFlatRepr Complex32 (Buffer Complex32)`. Internal to `Scalar/Complex32.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

/-- Tensors of `Complex32` are stored in packed `Buffer Complex32` (interleaved `re, im` floats,
8 bytes per element). Their `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the
generic `ArrayType` instances. -/
instance : HasDefaultFlatRepr Complex32 (Buffer Complex32) where

end NumLean
