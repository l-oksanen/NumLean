module

public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Tensor.RadixSort
public import NumLean.Tensor.Internal.LookupMap.Read
public import NumLean.Tensor.Internal.ScatterAdd.Kernels

/-!
# `CooTensor.toDense`: the scatter-add kernel

The kernel of `CooTensor.toDense` (`NumLean/Sparse/CooTensor.lean`), on the store of the indices and the
values, so that it does not mention `CooTensor`. It starts from `Tensor.replicate 0` and, for the
entries `k = 0, 1, …` in this order, reads the entry `values[k]` and the entry `out[indices[k]]` as
whole `X`s (`HasFlatRepr.uget` at the `USize` offsets `k * nX` and `indices[k] * nX`), and writes
`out[indices[k]] + values[k]` back (`HasFlatRepr.uset`), with `X`'s `+` and the accumulator on the left. It is the
kernel of `Tensor.scatterAdd`, `Tensor.Internal.scatterAddKernel` (`Tensor/Internal/ScatterAdd/Kernels.lean`), at
`dst := replicate 0`: the loop is `ArrayType.Internal.blocksLoop` of width `nX`, whose block operation is
`ArrayType.Internal.addElem`; it is not `scatterAddBlocks` at `a = 1`, which adds with `K`'s `*` and `+` and the
accumulator on the right (see `addElem`).
A repeated position therefore accumulates exactly as the fold `condFold` does, and the result is the
one of the fold for every `X`, floats included. It is the sequential law of a scatter-add that allows
collisions, applied in the order of the table.

The target index type is any `IndexType I' nI'`, so that `compress` can use the kernel with
`I' = Fin nnz'`. The size test is made once, before the loop (`ArrayType.ScatterFit`): the
kernel returns `none` (the caller runs the formula) if a size does not fit a `USize`. The entries
being positions below `nI` (`hb`) is a hypothesis of the kernel.

The kernel of `CooTensor.compress` (`compressKernel` in `KernelsSpec.lean`, dispatched by `Internal.compress`) runs three
stages: the stable sort permutation of the positions (`Tensor.Internal.radixSortAt?`, `Tensor/RadixSort.lean`), one pass along
it, on the store of its table at the entry type of that store (one match on the storage before the pass), that pushes each distinct position once into a store of the entry type chosen from `nI` and writes
the run number `slot[k]` of every entry (`Tensor.Internal.runNumbers`, `Tensor/Internal/Runs/Kernels.lean`), and the scatter-add above through `slot` into
`replicate 0` of one entry per run. The value of a run is then the sum of its entries in stored order
from `0`, with the accumulator on the left: the fold `(toDense x)[p]`, bit for bit.
-/

@[expose] public section

namespace NumLean

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal

universe u v

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι]
  {X : Type*} {nX nI nnz : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [Add X]

variable {I : Type*} [IndexType I nI]

/-- The dense tensor with the stored values `vals` added at the positions `s`, in order, into
`replicate 0`: the scatter-add kernel `Tensor.Internal.scatterAddKernel` (`Tensor/Internal/ScatterAdd/Kernels.lean`)
at `dst := replicate 0`, read on the index type `I`. `none` when a size does not fit a `USize` (the caller then
runs the formula). `hb`: every entry of `s` is a position below `nI`. -/
@[specialize] def scatterAddKernel [Zero X] (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) : Option (Tensor X I) :=
  match Tensor.Internal.scatterAddKernel s hs (Tensor.replicate (X := X) (I := Fin nI) (0 : X)) vals hb with
  | some d => some ⟨d.data, d.size_data⟩
  | none => none

end CooTensor.Internal

end NumLean
