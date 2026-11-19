module

public import NumLean.Interface.Host.Internal.TensorType

/-!
# The generic `TensorType`

The generic `TensorType Ks` for every `ArrayType Ks K`, at `low` priority so that a storage-specific
instance wins. It runs the strided walks of `Internal/LayoutWalk.lean` on the packed payload; loops
in `Internal/StridedTensorType.lean`.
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

