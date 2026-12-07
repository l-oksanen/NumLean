/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer
public import NumLean.Storage.Buffer.Build
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Buffer.Ops
public import NumLean.Storage.Buffer.OpsLemmas
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.ByteRepr
public import NumLean.Storage.ByteRepr.Instances
public import NumLean.Storage.ByteReprLemmas
public import NumLean.Storage.CopyInto
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatRepr.Equiv
public import NumLean.Storage.HasFlatRepr.Instances
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Storage.HostScalar
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.IndexInteger
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Storage.Internal.BufferReplicate
public import NumLean.Storage.Internal.ByteReprElem
public import NumLean.Storage.Internal.ByteReprProd
public import NumLean.Storage.Internal.HasFlatReprDeriving
public import NumLean.Storage.Internal.HasFlatReprProd
public import NumLean.Storage.Internal.IndexArray.Adjacent
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Storage.Internal.IndexArray.Fit
public import NumLean.Storage.Internal.IndexArray.Formula
public import NumLean.Storage.Internal.IndexArray.Kernels
public import NumLean.Storage.Internal.IndexArray.KernelsSpec
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Storage.Internal.IndexArray.Storage
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Storage.Internal.Native
public import NumLean.Storage.Internal.NativeLemmas
public import NumLean.Storage.Internal.OfFlatFn
public import NumLean.Storage.Internal.Scatter
public import NumLean.Storage.Scatter
public import NumLean.Storage.ScatterLemmas
public import NumLean.Storage.SetElem
public import NumLean.Storage.Uninit

/-!
# Storage: packed arrays of scalars

How values are laid out in memory. Every type and data instance is declared in a public file; the theorems
are in the `…Lemmas` files, those about `Buffer` in the namespace `Buffer.Lemmas`.

* `ByteRepr.lean`: fixed-size byte encodings of values; `ByteRepr/Instances.lean`: the encodings of the
  scalar types and of pairs.
* `Buffer.lean`, `Buffer/Ops.lean`, `Buffer/Build.lean`: `Buffer K`, a packed array over `ByteArray`, its
  updates and size-changing operations, and the uninitialised construction in place.
* `HasFlatRepr.lean` (with `HasFlatRepr/`): flat scalar storage of a type; `HasFlatRepr/Instances.lean`:
  the instances of pairs, sigma types and `Unit`.
* `SetElem.lean`, `CopyInto.lean`: the functional element update and the in-place copy.
* `Uninit.lean`: `UninitStorage`, a function whose result does not depend on the contents of its storage run
  on memory that is not initialised (`Buffer.withUninit`, trusted).
* `Scatter.lean`: `ArrayType.scatterBlocks` and `scatterAddBlocks`, the scatter of blocks through an index table
  (the loops are in `Internal/Scatter.lean`).
* `IndexArray.lean`, `IndexInteger.lean`: `IndexArray`, the one index storage of the host side (the tables of
  `Tensor.LookupMap` and `Tensor.Offsets`, the keys of `Tensor.bucket?` and `Tensor.radixSort?`, the indices of the sparse
  formats), in 32-bit words, 64-bit words or `Nat`s, and the entry class of their stores (`Internal/IndexArray/` has the
  representation, the dispatch on it and the kernels).

The lemmas are in `ByteReprLemmas.lean`, `BufferLemmas.lean`, `Buffer/OpsLemmas.lean`,
`Buffer/BuildLemmas.lean`, `HasFlatReprLemmas.lean`, `IndexArrayLemmas.lean`, `IndexIntegerLemmas.lean` and `ScatterLemmas.lean`. `Internal/` has the native little-endian
accessors (`Native.lean`), the constructions of the product encodings, and the loops behind the
`Buffer` operations.
-/

@[expose] public section
