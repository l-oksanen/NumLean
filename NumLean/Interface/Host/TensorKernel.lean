module

public import NumLean.Interface.Host.Internal.TensorKernel

/-!
# The generic tensor kernels

The generic `TensorKernelOps Ks K` and `ComplexTensorKernelOps Ks K`, at `low` priority; loops in
`Internal/StridedTensorKernel.lean`. Their lawful instances (on every storage) are in
`Internal/TensorKernel.lean`.
-/

@[expose] public section

namespace NumLean

/-- The element-wise maps and map-reductions on every storage of scalars. Low priority:
storage-specific instances (a device storage that runs the tree) take precedence. -/
instance (priority := low) instTensorKernelOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [ROps K] : TensorKernelOps Ks K :=
  NumLean.Internal.instTensorKernelOpsOfArrayType


/-- The element-wise maps and map-reductions on every storage of complex scalars. Low priority:
storage-specific instances (a device storage that runs the tree) take precedence. -/
instance (priority := low) instComplexTensorKernelOpsOfArrayType {Ks : Type} {K : Type}
    {R : Type} [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
        : ComplexTensorKernelOps Ks K :=
  NumLean.Internal.instComplexTensorKernelOpsOfArrayType

end NumLean

