/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.Buffer.Ops
public import NumLean.Storage.Buffer.OpsLemmas
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Storage.Buffer.Build
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.Host.Buffer
public import NumLean.Scalar.Complex64
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Interface.Host.TensorType
public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Interface.Host.TensorScatter

/-!
# `Complex64` on host storage

The default storage of tensors of `Complex64`: packed `Buffer Complex64`
(`HasDefaultFlatRepr`), whose `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the generic
`ArrayType` instances (the code that runs for `TensorRingOps` is the dispatch over the compiled kernels,
`Kernel/Host/Complex/Auto.lean`). The model instance `ComplexModelOps Float64 Complex64 (Buffer Complex64)`
is declared in `Kernel/Host/Model.lean`: it needs the tensor algebra, which needs this storage.
-/

@[expose] public section

/-! `HasDefaultFlatRepr Complex64 (Buffer Complex64)`. -/

namespace NumLean

/-- Tensors of `Complex64` are stored in packed `Buffer Complex64` (interleaved `re, im` doubles,
16 bytes per element). Their `TensorType` and `TensorScatterAddOps` are the generic `ArrayType`
instances; `TensorRingOps` is the generic one under a name (`Interface/Host/Float.lean`). -/
instance : HasDefaultFlatRepr Complex64 (Buffer Complex64) where

end NumLean
