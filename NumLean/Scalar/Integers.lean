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
public import NumLean.Tensor.BasicLemmas
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Algebra.Ring

/-!
# Integer scalars

`SemiringOps UInt8` and the `HasDefaultFlatRepr` instances that store tensors of the fixed-width
integer types in packed `Buffer`s.
-/

@[expose] public section

namespace NumLean

attribute [instance] UInt8.natCast

instance : SemiringOps UInt8 where
  nsmul n x := UInt8.ofNat (n * x.toNat)
  npow n x := UInt8.ofNat (x.toNat ^ n)

/-- Tensors of `UInt8` are stored in packed `Buffer UInt8`. -/
instance : HasDefaultFlatRepr UInt8 (Buffer UInt8) where

/-- Tensors of `UInt16` are stored in packed `Buffer UInt16`. -/
instance : HasDefaultFlatRepr UInt16 (Buffer UInt16) where
/-- Tensors of `UInt32` are stored in packed `Buffer UInt32`. -/
instance : HasDefaultFlatRepr UInt32 (Buffer UInt32) where
/-- Tensors of `UInt64` are stored in packed `Buffer UInt64`. -/
instance : HasDefaultFlatRepr UInt64 (Buffer UInt64) where
/-- Tensors of `Int8` are stored in packed `Buffer Int8`. -/
instance : HasDefaultFlatRepr Int8 (Buffer Int8) where
/-- Tensors of `Int16` are stored in packed `Buffer Int16`. -/
instance : HasDefaultFlatRepr Int16 (Buffer Int16) where
/-- Tensors of `Int32` are stored in packed `Buffer Int32`. -/
instance : HasDefaultFlatRepr Int32 (Buffer Int32) where
/-- Tensors of `Int64` are stored in packed `Buffer Int64`. -/
instance : HasDefaultFlatRepr Int64 (Buffer Int64) where

end NumLean
