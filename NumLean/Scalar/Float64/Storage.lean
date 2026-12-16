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
public import NumLean.Storage.HostScalar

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

/-- The bits of a `Float64`, as they are. -/
@[inline] def hostBits64 (x : Float64) : UInt64 := x.toBits

/-- The value of `hostCert64` at run time: the unit, which nothing reads (the certificate is erased in every
use but its presence). -/
unsafe def hostCert64Impl :
    HostScalar.Seal Float64 (Buffer Float64) .f64 hostBits64 inferInstance inferInstance inferInstance :=
  unsafeCast ()

/-- **The certificate that `Float64` with the storage `Buffer Float64` is a host float of binary64**
(`HostScalar`, `Storage/HostScalar.lean`). Trusted: a value of the certificate type, which safe Lean has none of.
What is believed of it: a value of `Float64` is at run time a C `double` (boxed in generic code, as Lean boxes
`Float64`), and a `Buffer Float64` is a scalar array whose bytes are the `double`s of its entries in order
(`Storage/Buffer.lean`), which is what the C of a kernel at this precision reads and stores. Logically an
unspecified value; nothing proved depends on it. **It is the certificate of NumLean's instances only**: its type is
indexed by NumLean's `ROps Float64` (IEEE arithmetic, the operations of core), `ArrayType (Buffer Float64) Float64` (the bytes
of the entries in order) and `HasDefaultFlatRepr Float64 (Buffer Float64)`, so a model whose instances are not
definitionally these (an `ROps Float64` whose `mul` adds) cannot carry it, and the C, which computes IEEE arithmetic
on the bytes, computes what the logic computes with these instances. -/
@[implemented_by hostCert64Impl]
opaque hostCert64 : HostScalar.Seal Float64 (Buffer Float64) .f64 hostBits64 inferInstance inferInstance inferInstance

/-- The host scalar `Float64` with the storage `Buffer Float64`: binary64, with its certificate `hostCert64`. -/
@[inline] def hostScalar64 : HostScalar Float64 (Buffer Float64) := ⟨.f64, hostBits64, hostCert64⟩

/-- `Float64` with the storage `Buffer Float64` is a host scalar. -/
instance instHasHostScalarFloat64 : HasHostScalar Float64 (Buffer Float64) := ⟨some hostScalar64⟩

end NumLean
