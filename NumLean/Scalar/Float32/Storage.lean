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
public import NumLean.Storage.HostScalar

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

/-- The bits of a `Float32`, zero-extended to 64 bits. -/
@[inline] def hostBits32 (x : Float32) : UInt64 := x.toBits.toUInt64

/-- The value of `hostCert32` at run time: the unit, which nothing reads (the certificate is erased in every
use but its presence). -/
unsafe def hostCert32Impl :
    HostScalar.Seal Float32 (Buffer Float32) .f32 hostBits32 inferInstance inferInstance inferInstance :=
  unsafeCast ()

/-- **The certificate that `Float32` with the storage `Buffer Float32` is a host float of binary32**
(`HostScalar`, `Storage/HostScalar.lean`). Trusted: a value of the certificate type, which safe Lean has none of.
What is believed of it: a value of `Float32` is at run time a C `float` (boxed in generic code, as Lean boxes
`Float32`), and a `Buffer Float32` is a scalar array whose bytes are the `float`s of its entries in order
(`Storage/Buffer.lean`), which is what the C of a kernel at this precision reads and stores. Logically an
unspecified value; nothing proved depends on it. **It is the certificate of NumLean's instances only**: its type is
indexed by NumLean's `ROps Float32` (IEEE arithmetic, the operations of core), `ArrayType (Buffer Float32) Float32` (the bytes
of the entries in order) and `HasDefaultFlatRepr Float32 (Buffer Float32)`, so a model whose instances are not
definitionally these (an `ROps Float32` whose `mul` adds) cannot carry it, and the C, which computes IEEE arithmetic
on the bytes, computes what the logic computes with these instances. -/
@[implemented_by hostCert32Impl]
opaque hostCert32 : HostScalar.Seal Float32 (Buffer Float32) .f32 hostBits32 inferInstance inferInstance inferInstance

/-- The host scalar `Float32` with the storage `Buffer Float32`: binary32, with its certificate `hostCert32`. -/
@[inline] def hostScalar32 : HostScalar Float32 (Buffer Float32) := ⟨.f32, hostBits32, hostCert32⟩

/-- `Float32` with the storage `Buffer Float32` is a host scalar. -/
instance instHasHostScalarFloat32 : HasHostScalar Float32 (Buffer Float32) := ⟨some hostScalar32⟩

end NumLean
