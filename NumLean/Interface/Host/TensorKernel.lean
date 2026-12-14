/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Internal.TensorKernel
public import NumLean.Storage.HostScalar

/-!
# The generic tensor kernels

* `instTensorKernelOpsOfArrayType`: the generic `TensorKernelOps Ks K`, by NumLean's loops
  (`Internal/StridedTensorKernel.lean`). A definition, **not an instance**: a storage declares its instance.
* `instTensorKernelOpsArray`: the instance of the specification storage `Array K`, the generic loops.
* `instComplexTensorKernelOpsOfArrayType`: the generic `ComplexTensorKernelOps Ks K`, the one instance of the
  library (low priority, for a storage of another package that declares its own).

So a storage and a real scalar have **one** instance of `TensorKernelOps`, and no priority chooses between two:
`Array K` here; `Buffer Float32`, `Buffer Float64` in `Kernel/Host/Ops/MapMax.lean` (the `Buffer` fast path of
`Host/BufferTensorKernel.lean` with the compiled fold of the maximum). The lawful instances (on every storage) are
in `Internal/TensorKernel.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean

/-- The element-wise maps and map-reductions on every storage of scalars, by NumLean's loops. Not an instance:
a storage declares its instance (`instTensorKernelOpsArray`). -/
@[instance_reducible] def instTensorKernelOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [ROps K] : TensorKernelOps Ks K :=
  NumLean.Internal.instTensorKernelOpsOfArrayType


/-- A scalar stored in an `Array` is no host scalar: no C reads an array of objects. -/
instance instHasHostScalarArray {K : Type} [HasDefaultFlatRepr K (Array K)] [ROps K] : HasHostScalar K (Array K) where

/-- The element-wise maps and map-reductions of the specification storage `Array K`: the generic loops. -/
instance instTensorKernelOpsArray {K : Type} [HasDefaultFlatRepr K (Array K)] [ROps K] :
    TensorKernelOps (Array K) K :=
  instTensorKernelOpsOfArrayType

/-- The element-wise maps and map-reductions on every storage of complex scalars. Low priority:
storage-specific instances (a device storage that runs the tree) take precedence. -/
instance (priority := low) instComplexTensorKernelOpsOfArrayType {Ks : Type} {K : Type}
    {R : Type} [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
        : ComplexTensorKernelOps Ks K :=
  NumLean.Internal.instComplexTensorKernelOpsOfArrayType

end NumLean

