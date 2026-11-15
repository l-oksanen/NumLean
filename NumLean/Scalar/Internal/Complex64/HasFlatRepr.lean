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
public import NumLean.Scalar.Internal.Complex64.Basic
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Interface.Host.Internal.TensorType
public import NumLean.Interface.Host.Internal.TensorAlgebra
public import NumLean.Interface.Host.Internal.TensorScatter

/-! `HasDefaultFlatRepr Complex64 (Buffer Complex64)`. Internal to `Scalar/Complex64.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

/-- Tensors of `Complex64` are stored in packed `Buffer Complex64` (interleaved `re, im` doubles,
16 bytes per element). Their `TensorType` and `TensorScatterAddOps` are the generic `ArrayType`
instances; `TensorRingOps` is the generic one with the native `dot`/`gemv`/`gemm`
(`Interface/Host/Internal/Complex64/TensorAlgebra.lean`). -/
instance : HasDefaultFlatRepr Complex64 (Buffer Complex64) where

end NumLean
