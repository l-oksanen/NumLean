/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.ComplexTensorKernel
public import NumLean.Interface.Host
public import NumLean.Interface.MapExpr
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
* `TensorKernel.lean`, `ComplexTensorKernel.lean`: the kernel maps, which take the tree of the map.
* `MapExpr.lean`, `MapExpr/`: that tree (`MapExpr`, `ComplexMapExpr`, `RealMapExpr`), found from a lambda by the
  tactic `compile_map`; their kernels are in `Kernel/Lib/` (`MapLayout.lean`, `MapReduce.lean`, `ComplexMap.lean`).
* `TensorScatter.lean`: `TensorScatterAddOps`, the ordered scatter-add.

The entry lemmas are in `ArrayTypeLemmas.lean` and `TensorAlgebraLemmas.lean`. `Spec/` has the `Vector`
specifications of the operations and their lemmas, the exact model of each class. `Host.lean` brings
the implementations on packed `Buffer` storage; they are in `Host/Internal/`. The float instances are in
`Host/Float.lean`; the code that runs for them is the compiled kernel language (`Kernel/Host/`).
-/

@[expose] public section
