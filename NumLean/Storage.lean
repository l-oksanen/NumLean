module

public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferBuild
public import NumLean.Storage.BufferBuildLemmas
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.BufferOps
public import NumLean.Storage.BufferOpsLemmas
public import NumLean.Storage.ByteRepr
public import NumLean.Storage.ByteReprLemmas
public import NumLean.Storage.CopyInto
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatRepr.Equiv
public import NumLean.Storage.HasFlatRepr.Instances
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.IndexInteger
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Storage.Internal.ByteReprElem
public import NumLean.Storage.Internal.ByteReprProd
public import NumLean.Storage.Internal.ByteReprScalars
public import NumLean.Storage.Internal.HasFlatReprDeriving
public import NumLean.Storage.Internal.HasFlatReprProd
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Storage.Internal.IndexArray.Kernels
public import NumLean.Storage.Internal.IndexArray.Predicates
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Storage.Internal.IndexArray.Search
public import NumLean.Storage.Internal.IndexArray.Storage
public import NumLean.Storage.Internal.Native
public import NumLean.Storage.Internal.NativeLemmas
public import NumLean.Storage.Internal.OfFlatFn
public import NumLean.Storage.SetElem

/-!
# Storage: packed arrays of scalars

How values are laid out in memory.

* `ByteRepr.lean`: fixed-size byte encodings of values.
* `Buffer.lean`, `BufferOps.lean`, `BufferBuild.lean`: `Buffer K`, a packed array over `ByteArray`, its
  updates and size-changing operations, and the uninitialised construction in place.
* `HasFlatRepr.lean` (with `HasFlatRepr/`): flat scalar storage of a type.
* `SetElem.lean`, `CopyInto.lean`: the functional element update and the in-place copy.
* `IndexArray.lean`, `IndexInteger.lean`: arrays of indices stored in 32-bit words, 64-bit words or `Nat`s, and the
  entry class of their stores (`Internal/IndexArray/` has the representation, the dispatch on it and the kernels).

The lemmas are in `ByteReprLemmas.lean`, `BufferLemmas.lean`, `BufferOpsLemmas.lean`,
`BufferBuildLemmas.lean`, `HasFlatReprLemmas.lean`, `IndexArrayLemmas.lean` and `IndexIntegerLemmas.lean`. `Internal/` has the native little-endian
accessors (`Native.lean`), the encodings of the scalars and products, and the loops behind the
`Buffer` operations.
-/

@[expose] public section
