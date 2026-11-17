module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Sparse.Internal.Gather.GatherAt

/-!
# `Tensor.gatherAt`: gather through an index array

`xs.gatherAt idx h` is the tensor of the entries `xs[idx[k]]`, `k < m`, for an `IndexArray` `idx` whose
entries are below the length `n` of `xs` (`h`). It is NumLean's `Tensor.gather`
(`Data/Tensor/Gather.lean`) with the index array in place of a `LookupMap`, which is a `Buffer UInt64`
and so a 64-bit table.

`gatherAt` is one line, a call of `Tensor.Internal.gatherAt` (`Internal/Gather/GatherAt.lean`), and
`@[inline]`: it is generic in the entry type, so a caller specialises it, as for `IndexArray.foldl`. The size
rule and one match on the storage of `idx` run one kernel (`Internal/Gather/Kernels.lean`, spec in
`Internal/Gather/Spec.lean`) at `UInt32`, `UInt64` or `Nat`, built like NumLean's `copyGatherImpl` (one
`ArrayType.ofFnBlocks`, the reads unchecked); the cold formula runs where a size does not fit a `USize`. Its
meaning is the theorem `getElem_gatherAt`.
-/

@[expose] public section

namespace NumLean

namespace Tensor

variable {X : Type} {Ks : Type} {K : Type} {nX n m : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX]

/-- The tensor of the entries `xs[idx[k]]`: the size rule and one match on the storage of `idx`, which runs
the gather kernel at the entry type of the storage. -/
@[inline] def gatherAt [HasDefaultFlatRepr K Ks] [TensorType Ks] (xs : Tensor X (Fin n))
    (idx : IndexArray m) (h : idx.Bounded n) : Tensor X (Fin m) :=
  Internal.gatherAt xs idx h

@[simp] theorem getElem_gatherAt [HasDefaultFlatRepr K Ks] [TensorType Ks] (xs : Tensor X (Fin n))
    (idx : IndexArray m) (h : idx.Bounded n) (k : Fin m) :
    (xs.gatherAt idx h)[k] = xs[(⟨idx[k], h k⟩ : Fin n)] :=
  Internal.getElem_gatherAt xs idx h k

attribute [irreducible] gatherAt

end Tensor

end NumLean
