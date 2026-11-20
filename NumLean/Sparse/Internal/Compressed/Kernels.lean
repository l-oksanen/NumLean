module

public import NumLean.Sparse.Internal.Compressed.Formula
public import NumLean.Tensor.Internal.GatherAt.KernelsSpec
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
   segments) gathered through the permutation (`IndexArray.gather`), in the storage chosen from `a`;
4. the values gathered through the permutation table (`Tensor.Internal.gatherAtKernel` with the table as a
   64-bit index store; `Tensor.gather` needs `X : Type` and `TensorType`, which the signature of
   `compressByInner` does not have): moved, bit for bit.

The facts of the new pattern are proofs from `Formula.lean`: the pointers are `countOffsets`
(`offsetsValid_countOffsets`, `getElem_countOffsets_last`), the new indices are below `a`
(`IndexArray.Lemmas.Bounded.gather`), and they increase within each new segment because the sort is stable
(`Tensor.Internal.radixSortAt?_spec`, then `countOffsets_segment_iff_of_sort` and `outer_lt_of_sort`). That a result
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
the outer indices gathered through the permutation (`IndexArray.gather` of `positions 1 0 a`) and the values
gathered through its table (`Tensor.Internal.gatherAtKernel`). `none` where the sort is rejected or the gather
of the values does not fit; the caller then runs the formula. Every fact of the new pattern is a proof. -/
@[specialize] def Internal.compressByInnerKernel [Zero X] (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (_hn : L.pattern.nnz < USize.size)
    (hx : Quot.mk _ (wrap s hs) = L.pattern.indices) : Option (CompressedLayout X b a) :=
  match h : Tensor.Internal.radixSortAt? s hs b with
  | none => none
  | some perm =>
    match Tensor.Internal.gatherAtKernel (ι := UInt64) perm.table (Tensor.Lemmas.LookupMap.table_size perm) L.values
        (fun k hk => Tensor.LookupMap.Internal.uget_table_lt perm k hk) with
    | some vals =>
      some ⟨⟨L.pattern.nnz, Tensor.countOffsets b L.pattern.indices L.pattern.bounded,
        (CompressedPattern.Internal.positionsCompiled L.pattern 1 0 a (Internal.outer_lt L)).gather perm,
        Tensor.Lemmas.offsetsValid_countOffsets _ _ _, Tensor.Lemmas.getElem_countOffsets_last _ _ _,
        IndexArray.Lemmas.Bounded.gather (CompressedPattern.Internal.bounded_positionsCompiled L.pattern 1 0 a (Internal.outer_lt L)) perm,
        Internal.sorted_gather_of_sort L (Internal.stableSortOf_radixSortAt? L s hs hx h)⟩,
        vals⟩
    | none => none

end CompressedLayout

end NumLean
