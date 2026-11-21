module

public import NumLean.SmallTensor.Internal.Ragged.BlockDispatch
public import NumLean.SmallTensor.Notation
public import NumLean.Tensor.Notation

/-!
# Block products of ragged tensors of small matrices

The segmented reductions of `Tensor/Indirect.lean` with a small matrix in place of a scalar value: a ragged tensor
`xs : Tensor.Ragged R^⟦m, n⟧ nSegments nValues` holds the blocks and the offsets of a block sparse row (BSR) matrix,
and a lookup map its block column indices.

* `Tensor.Ragged.segmentGatherBlockMatVec xs map x`: the segmented block product with a gathered operand, block `s`
  the sum of `xs.values[k].matVecMul x[map.get k]` over the positions `k` of segment `s` (the product of a BSR matrix
  with a vector of blocks), fused in one pass with no gathered array.

They are operations on `Tensor.Ragged`, but they live here and not in `Tensor/`: their blocks are `SmallTensor`s, and
`SmallTensor/` imports `Tensor/`, so `Tensor/` cannot import `SmallTensor/`.

The theorems are in `SmallTensor/RaggedLemmas.lean`, in the namespace `Tensor.Lemmas.Ragged`, with the laws of the
other segmented reductions: the segment sum of the block products at a commutative ring
(`getElem_segmentGatherBlockMatVec`), then the fold in increasing position from `0` for every scalar, floats included
(`getElem_segmentGatherBlockMatVec_eq_foldSegment`).
-/

@[expose] public section

namespace NumLean

open Tensor

/-! ## A segmented block product with a gathered operand (the BSR product)

`xs.segmentGatherBlockMatVec map x` is the tensor whose block `s` is the sum of the small products
`xs.values[k].matVecMul x[map.get k]` over the positions `k` of segment `s`: a gather of the blocks of `x` through
`map`, one small matrix-vector product per value and the segment sum. The additions are in increasing position from
`0`, with the accumulator on the left, and each small product is `SmallTensor.matVecMul`, whose sums are
left-associated and whose stored scalar is the left factor of every scalar product. It is one call of
`Ragged.Internal.segmentGatherBlockMatVec` (`SmallTensor/Internal/Ragged/BlockDispatch.lean`): one dispatch on the
storages of the offsets and of `map`, then the segment walk with a block step built at the shape of the caller. It is
`@[inline]`, so that at a literal shape the block step is straight-line scalar code; call it at a literal shape. -/

section SegmentGatherBlockMatVec

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type}
  [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {m n nSegments nValues nx : Nat}

/-- The segmented block product with a gathered operand: block `s` adds `xs.values[k].matVecMul x[map.get k]` over the
positions `k` of segment `s`, in increasing position, from `0`, with the accumulator on the left and the stored scalar
as the left factor, in one pass with no gathered array. -/
@[inline] def Tensor.Ragged.segmentGatherBlockMatVec [Zero R] [Add R] [Mul R]
    (xs : Tensor.Ragged R^⟦m, n⟧ nSegments nValues) (map : Tensor.LookupMap nValues nx) (x : R^⟦n⟧^[nx]) :
    R^⟦m⟧^[nSegments] :=
  Tensor.Ragged.Internal.segmentGatherBlockMatVec xs map x

end SegmentGatherBlockMatVec

end NumLean
