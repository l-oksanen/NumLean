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
public import NumLean.Scalar.Float64
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Interface.Host.TensorType
public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Interface.Host.TensorScatter

/-!
# `Float64` on host storage

The default storage of tensors of `Float64`: packed `Buffer Float64`
(`HasDefaultFlatRepr`), whose `TensorType` and `TensorScatterAddOps` are the generic `ArrayType` instances; its
`TensorRingOps` is the dispatch between the generic loops and the compiled kernels (`Kernel/Host/Auto.lean`). The model instance `RealModelOps Float64 (Buffer Float64)`
is declared in `Kernel/Host/Model.lean`: it needs the tensor algebra, which needs this storage.
-/

@[expose] public section

/-! `HasDefaultFlatRepr Float64` with `Buffer Float64` storage and the tensor instances at it. -/

namespace NumLean

/-- Tensors of `Float64` are stored in packed `Buffer Float64`. Their `TensorType`, `TensorRingOps` and
`TensorScatterAddOps` are the generic `ArrayType` instances, specialised at this storage. -/
instance : HasDefaultFlatRepr Float64 (Buffer Float64) where

end NumLean
