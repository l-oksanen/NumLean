/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Float32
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
public import NumLean.Scalar.Internal.FastLiterals
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Interface.Host.TensorType
public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Interface.Host.TensorScatter

/-!
# `Float32` on host storage

The default storage of tensors of `Float32`: packed `Buffer Float32`
(`HasDefaultFlatRepr`), whose `TensorType` and `TensorScatterAddOps` are the generic `ArrayType` instances; its
`TensorRingOps` is the dispatch between the generic loops and the compiled kernels (`Kernel/Host/Auto.lean`). The model instance `RealModelOps Float32 (Buffer Float32)`
is declared in `Kernel/Host/Model.lean`: it needs the tensor algebra, which needs this storage.
-/

@[expose] public section

/-! `HasDefaultFlatRepr Float32` with `Buffer Float32` storage and the tensor instances at it. -/

namespace NumLean

/-- Tensors of `Float32` are stored in packed `Buffer Float32`; their tensor algebra comes from the
generic `ArrayType` instances. -/
instance : HasDefaultFlatRepr Float32 (Buffer Float32) where

end NumLean
