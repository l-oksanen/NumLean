/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.Ragged.BlockDispatch
public import NumLean.SmallTensor.Internal.Ragged.BlockScatterDispatch
public import NumLean.SmallTensor.Notation
public import NumLean.Tensor.Notation

/-!
# Block products of ragged tensors of small matrices

The segmented reductions of `Tensor/Indirect.lean` with a small matrix in place of a scalar value: a ragged tensor
`xs : Tensor.Ragged R^⟦m, n⟧ nSegments nValues` holds the blocks and the offsets of a block sparse row (BSR) matrix,
and a lookup map its block column indices.

* `Tensor.Ragged.segmentGatherBlockMatVec xs map x`: the segmented block product with a gathered operand, block `s`
  the sum of `xs.values[k].matVecMul x[map.get k]` over the positions `k` of segment `s` (the product of a BSR matrix
  with a vector of blocks), fused in one pass with no gathered array;
* `Tensor.Ragged.scatterAddBlockMatVec xs map scale dst`: the scaled block scatter, `dst` with the small products
  `(SmallTensor.transpose xs.values[k]).matVecMul scale[s]` added at the block `map.get k` for the positions `k` of every
  segment `s` (the product of a vector of blocks with a BSR matrix from the left, in place when `dst` is exclusive).

They are operations on `Tensor.Ragged`, but they live here and not in `Tensor/`: their blocks are `SmallTensor`s, and
`SmallTensor/` imports `Tensor/`, so `Tensor/` cannot import `SmallTensor/`.

The theorems are in `SmallTensor/RaggedLemmas.lean`, in the namespace `Tensor.Lemmas.Ragged`, with the laws of the
other segmented reductions: the segment sum of the block products at a commutative ring
(`getElem_segmentGatherBlockMatVec`), then the fold in increasing position from `0` for every scalar, floats included
(`getElem_segmentGatherBlockMatVec_eq_foldSegment`); likewise for the scatter (`getElem_scatterAddBlockMatVec`,
`getElem_scatterAddBlockMatVec_eq_foldl`).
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

/-! ## A scaled block scatter along the segments (the BSR product from the left)

`xs.scatterAddBlockMatVec map scale dst` is `dst` with, for the segments `s` in order and the positions `k` of each in
order, the small product `(SmallTensor.transpose xs.values[k]).matVecMul scale[s]` added at the block `map.get k`: the
scatter-add of the transposed blocks times the block of `scale` of their segment, the product of a vector of blocks with a
BSR matrix from the left (`scale` the vector, `map` the block column indices, `dst` the start of the result). It adds in
increasing position, from `dst`, with the accumulator on the left, each small product being `SmallTensor.matVecMul` of
the transposed block, whose sums are left-associated and whose stored scalar is the left factor of every scalar product.
A repeated block accumulates, `scale[s]` is read once per segment, and the update is in place when `dst` is exclusive. It
is one call of `Ragged.Internal.scatterAddBlockMatVec` (`SmallTensor/Internal/Ragged/BlockScatterDispatch.lean`): one
dispatch on the storages of the offsets and of `map`, then the segment walk with a load and a block step built at the
shape of the caller. It is `@[inline]`, so that at a literal shape the block step is straight-line scalar code; call it at
a literal shape. -/

section ScatterAddBlockMatVec

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type}
  [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {m n nSegments nValues nd : Nat}

/-- The scaled block scatter: `dst` with `(SmallTensor.transpose xs.values[k]).matVecMul scale[s]` added at the block
`map.get k`, for the segments `s` in order and the positions `k` of each in order, the accumulator on the left. A repeated
block accumulates, and the update is in place when `dst` is exclusive. -/
@[inline] def Tensor.Ragged.scatterAddBlockMatVec [Zero R] [Add R] [Mul R]
    (xs : Tensor.Ragged R^⟦m, n⟧ nSegments nValues) (map : Tensor.LookupMap nValues nd)
    (scale : R^⟦m⟧^[nSegments]) (dst : R^⟦n⟧^[nd]) : R^⟦n⟧^[nd] :=
  Tensor.Ragged.Internal.scatterAddBlockMatVec xs map scale dst

end ScatterAddBlockMatVec

end NumLean
