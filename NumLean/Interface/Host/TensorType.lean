/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Internal.TensorType

/-!
# The generic `TensorType`

The generic `TensorType Ks` for every `ArrayType Ks K`, at `low` priority so that a storage-specific
instance wins. `copyGather` is the gather dispatch `Tensor.Internal.gatherBlocks`
(`Tensor/Internal/Gather/Dispatch.lean`: one match on the storage of the `IndexArray` table, a kernel per
width, proved, no trusted code); the other operations run the strided walks of `Internal/LayoutWalk.lean`
on the packed payload, with the loops in `Internal/StridedTensorType.lean`.
-/

@[expose] public section

namespace NumLean

/-- The data-moving tensor operations on every storage of scalars. Low priority, like the other
generic
instances: a storage-specific instance, such as the `TensorType` field of a `ComplexModelOps`, wins
whatever the order of the imports. -/
instance (priority := low) {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    : TensorType Ks :=
  NumLean.Internal.instTensorTypeKs

end NumLean

