module

public import NumLean.Data.Buffer
public import NumLean.Scalar.Internal.Complex64.Basic
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Data.ArrayType.TensorType
public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.ArrayType.TensorScatter

/-! `HasDefaultFlatRepr Complex64 (Buffer Complex64)`. Internal to `Scalar/Complex64.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

/-- Tensors of `Complex64` are stored in packed `Buffer Complex64` (interleaved `re, im` doubles,
16 bytes per element). Their `TensorType` and `TensorScatterAddOps` are the generic `ArrayType`
instances; `TensorRingOps` is the generic one with the native `dot`/`gemv`/`gemm`
(`Complex64/TensorAlgebra.lean`). -/
instance : HasDefaultFlatRepr Complex64 (Buffer Complex64) where

end NumLean
