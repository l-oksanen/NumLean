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
public import NumLean.Scalar.Complex32
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Interface.Host.TensorType
public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Interface.Host.TensorScatter

/-!
# `Complex32` on host storage

The default storage of tensors of `Complex32`: packed `Buffer Complex32`
(`HasDefaultFlatRepr`), whose `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the generic
`ArrayType` instances (the code that runs for `TensorRingOps` is the dispatch over the compiled kernels,
`Kernel/Host/Complex/Auto.lean`). The model instance `ComplexModelOps Float32 Complex32 (Buffer Complex32)`
is declared in `Kernel/Host/Model.lean`: it needs the tensor algebra, which needs this storage.
-/

@[expose] public section

/-! `HasDefaultFlatRepr Complex32 (Buffer Complex32)`. -/

namespace NumLean

/-- Tensors of `Complex32` are stored in packed `Buffer Complex32` (interleaved `re, im` floats,
8 bytes per element). Their `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the
generic `ArrayType` instances. -/
instance : HasDefaultFlatRepr Complex32 (Buffer Complex32) where

end NumLean
