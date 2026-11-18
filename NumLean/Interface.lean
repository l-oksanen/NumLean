module

public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.ArrayTypeScatter
public import NumLean.Interface.ArrayTypeScatterLemmas
public import NumLean.Interface.ComplexTensorKernel
public import NumLean.Interface.Host
public import NumLean.Interface.Spec.LayoutMap
public import NumLean.Interface.Spec.LayoutMapLemmas
public import NumLean.Interface.Spec.TensorAlgebra
public import NumLean.Interface.Spec.TensorAlgebraFoldl
public import NumLean.Interface.Spec.TensorAlgebraLemmas
public import NumLean.Interface.Spec.TensorKernel
public import NumLean.Interface.Spec.TensorKernelLemmas
public import NumLean.Interface.Spec.TensorScatter
public import NumLean.Interface.Spec.TensorScatterLemmas
public import NumLean.Interface.Spec.TensorType
public import NumLean.Interface.Spec.TensorTypeLemmas
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Interface.TensorKernel
public import NumLean.Interface.TensorScatter
public import NumLean.Interface.TensorType

/-!
# Interface: the tensor classes and their host implementations

The classes that the storage of tensors implements.

* `ArrayType.lean`: unsized array storage.
* `TensorType.lean`: moving data around in tensors (copy, gather, swap).
* `TensorAlgebra.lean`: `TensorRingOps`, the tensor algebra operations (dot, gemv, gemm, …).
* `TensorKernel.lean`, `ComplexTensorKernel.lean`: the kernel maps.
* `TensorScatter.lean`: `TensorScatterAddOps`, the ordered scatter-add.
* `ArrayTypeScatter.lean`: `ArrayType.scatterBlocks` and `scatterAddBlocks`, the scatter of blocks through an
  index table.

The entry lemmas are in `ArrayTypeLemmas.lean`, `ArrayTypeScatterLemmas.lean` and `TensorAlgebraLemmas.lean`. `Spec/` has the `Vector`
specifications of the operations and their lemmas, the exact model of each class. `Host.lean` brings
the implementations on packed `Buffer` storage; they are in `Host/Internal/`, including the C kernels
of `Complex64`.
-/

@[expose] public section
