/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.Compressed.Formula
public import NumLean.Tensor.Internal.Gather.TensorGather
public import NumLean.Storage.Internal.IndexArray.WithStorage

/-!
# The kernel of `CompressedLayout.compressByInner`

`Internal.compressByInnerKernel` runs the conversion on the store `s` of the inner indices of a layout `L`, a
counting sort by the inner index, composed of kernels:

1. the stable sort permutation of the inner indices, bound `b` (`Tensor.Internal.radixSortAt?`: one
   `bucket?` pass when `b ≤ max (2 * nnz) (2 ^ 16)`, LSD radix passes otherwise), sorted position ↦ source
   position;
2. the new pointers, `countOffsets b indices` (the inner indices need no sort to be counted);
3. the new inner indices, the outer index of every stored entry (`positions 1 0 a`, one pass over the
   segments) composed with the permutation (`LookupMap.comp`, the composition kernel), in the storage of the
   positions;
4. the values gathered through the permutation (`Tensor.Internal.gatherTensor`, the storage-level gather
   dispatch; `Tensor.gather` needs `TensorType`, which the signature of `compressByInner` does not have):
   moved, bit for bit.

The facts of the new pattern are proofs from `Formula.lean`: the pointers are `countOffsets`
(`offsetsValid_countOffsets`, `getElem_countOffsets_last`), the new indices are below `a`
(`LookupMap.comp_bounded`), and they increase within each new segment because the sort is stable
(`Tensor.Internal.radixSortAt?_spec`, then `countOffsets_le_and_lt_iff_of_sort` and `outer_lt_of_sort`). That a result
of the kernel is the formula is `Internal.compressByInnerKernel_eq` (`KernelsSpec.lean`); the dispatch is
`Dispatch.lean`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {a b : Nat}

open SparseVector.Internal CompressedPattern CooTensor.Internal IndexInteger IndexArray.Internal Tensor
open NumLean.Tensor.Lemmas

variable {ι : Type} [IndexInteger ι]

/-- The conversion on the store `s` of the inner indices of `L` (the link `hx`): the stable sort
permutation of the inner indices (`Tensor.Internal.radixSortAt?`, bound `b`), the counted pointers (`countOffsets`),
the outer indices composed with the permutation (`LookupMap.comp` of the lookup map of `positions 1 0 a`) and
the values gathered through it (`Tensor.Internal.gatherTensor`). `none` where the sort is rejected; the caller then
runs the formula. Every fact of the new pattern is a proof. -/
@[specialize] def Internal.compressByInnerKernel [Zero X] (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (_hn : L.pattern.nnz < USize.size)
    (hx : Quot.mk _ (wrap s hs) = L.pattern.indices.table) : Option (CompressedLayout X b a) :=
  match h : Tensor.Internal.radixSortAt? s hs b with
  | none => none
  | some perm =>
    let positions : LookupMap L.pattern.nnz a :=
      ⟨CompressedPattern.Internal.linearCompiled L.pattern 1 0 a (Internal.outer_lt L),
        CompressedPattern.Internal.bounded_linearCompiled L.pattern 1 0 a (Internal.outer_lt L)⟩
    some ⟨⟨L.pattern.nnz,
      ⟨Tensor.countOffsets b L.pattern.indices.table L.pattern.indices.bounded,
        Tensor.Lemmas.offsetsValid_countOffsets _ _ _, Tensor.Lemmas.getElem_countOffsets_last _ _ _⟩,
      LookupMap.comp positions perm,
      Internal.sorted_gather_of_sort L (Internal.stableSortOf_radixSortAt? L s hs hx h)⟩,
      Tensor.Internal.gatherTensor L.values perm⟩

end CompressedLayout

end NumLean
