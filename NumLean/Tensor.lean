module

public import NumLean.Tensor.Algebra.Equiv
public import NumLean.Tensor.Algebra.Module
public import NumLean.Tensor.Algebra.Normed
public import NumLean.Tensor.Algebra.NormedLemmas
public import NumLean.Tensor.Algebra.NormedRCLike
public import NumLean.Tensor.Algebra.Ops
public import NumLean.Tensor.Algebra.Products
public import NumLean.Tensor.Algebra.ProductsLemmas
public import NumLean.Tensor.Algebra.RealImag
public import NumLean.Tensor.Algebra.ToRn
public import NumLean.Tensor.Algebra.ViewProducts
public import NumLean.Tensor.Algebra.ViewProductsLemmas
public import NumLean.Tensor.Append
public import NumLean.Tensor.Basic
public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Bucket
public import NumLean.Tensor.Compressed
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.Convert
public import NumLean.Tensor.Gather
public import NumLean.Tensor.HasFlatRepr
public import NumLean.Tensor.Instances.CopyInto
public import NumLean.Tensor.Instances.ScalarOf
public import NumLean.Tensor.Internal.BucketCertificate
public import NumLean.Tensor.Internal.BucketSort
public import NumLean.Tensor.Internal.Compressed.Entry
public import NumLean.Tensor.Internal.Compressed.Get
public import NumLean.Tensor.Internal.Compressed.Kernels
public import NumLean.Tensor.Internal.Compressed.Positions
public import NumLean.Tensor.Internal.Compressed.PositionsSpec
public import NumLean.Tensor.Internal.Compressed.SearchSegment
public import NumLean.Tensor.Internal.Compressed.SegmentLoop
public import NumLean.Tensor.Internal.CountOffsets
public import NumLean.Tensor.Internal.CountOffsetsDispatch
public import NumLean.Tensor.Internal.CountOffsetsSpec
public import NumLean.Tensor.Internal.Flat
public import NumLean.Tensor.Internal.GatherAt.GatherAt
public import NumLean.Tensor.Internal.GatherAt.Kernels
public import NumLean.Tensor.Internal.GatherAt.Spec
public import NumLean.Tensor.Internal.IndexArrayGather
public import NumLean.Tensor.Internal.KernelEntries
public import NumLean.Tensor.Internal.LookupMapRead
public import NumLean.Tensor.Internal.Notation.Elab
public import NumLean.Tensor.Internal.Notation.Meta
public import NumLean.Tensor.Internal.Notation.Slice
public import NumLean.Tensor.Internal.ProductEntries
public import NumLean.Tensor.Internal.RadixSort
public import NumLean.Tensor.Internal.RadixSortSpec
public import NumLean.Tensor.Internal.ReadBlock
public import NumLean.Tensor.Internal.RealAction
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.Map
public import NumLean.Tensor.MapLemmas
public import NumLean.Tensor.MaxEntry
public import NumLean.Tensor.NDArray
public import NumLean.Tensor.NDArrayLemmas
public import NumLean.Tensor.Notation
public import NumLean.Tensor.RadixSort
public import NumLean.Tensor.Ragged
public import NumLean.Tensor.Reshape
public import NumLean.Tensor.Scatter
public import NumLean.Tensor.Transpose
public import NumLean.Tensor.View
public import NumLean.Tensor.ViewLemmas

/-!
# Tensor: tensors of static shape over packed storage

`Tensor X I`, a tensor of scalars `X` indexed by `I`, over a storage.

* `Basic.lean`, `Convert.lean`: the structure, `get`/`set` and the conversions to and from vectors and
  arrays.
* `Map.lean`, `Reshape.lean`, `Append.lean`, `Transpose.lean`, `MaxEntry.lean`: element-wise maps and
  reductions, reindexing, growing, the transpose.
* `Gather.lean`, `Lookup.lean`, `Scatter.lean`, `Bucket.lean`, `Ragged.lean`: gathers, scatters, packed
  lookup maps, stable bucketing and ragged tensors.
* `Compressed.lean`: `CompressedPattern` and `CompressedLayout`, the layout of CSR and CSC, and its folds.
  `RadixSort.lean`: radix sort of packed keys.
* `View.lean`: views of tensors. `NDArray.lean`: tensors of runtime rank and shape.
  `HasFlatRepr.lean`: tensors as elements of tensors. `Notation.lean`: the tensor notation.
* `Algebra/`: entry-wise operations, products, the module and normed structures, the real image
  `toRn`, the entry-coordinate equivalences.
* `Instances/`: `CopyInto` and the scalar markers for tensors.

The lemmas are in `BasicLemmas.lean`, `MapLemmas.lean`, `ViewLemmas.lean`, `NDArrayLemmas.lean` and the
`…Lemmas` files of `Algebra/` and `CompressedLemmas.lean`. `Internal/` has the flat access, the notation
elaborators, the bucketing proofs and the compressed, gather-at, count-offsets and radix-sort kernels.
-/

@[expose] public section
