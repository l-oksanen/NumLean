module

public import NumLean.Interface.Host.Internal.TensorAlgebra

/-!
# The generic `TensorRingOps`

The generic `TensorRingOps Ks K` (`[RingOps K] [Star K]`), at `low` priority; loops in
`Internal/StridedTensorAlgebra.lean`. The exact `LawfulTensorRingOps` instance (at `Array` storage
only) is in `Internal/TensorAlgebra.lean`.
-/

@[expose] public section

namespace NumLean

/-- The tensor algebra operations on every storage of scalars. Low priority: storage-specific
instances (the `Complex64` native kernels) take precedence. -/
instance (priority := low) instTensorRingOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] : TensorRingOps Ks K :=
  NumLean.Internal.instTensorRingOpsOfArrayType

end NumLean

