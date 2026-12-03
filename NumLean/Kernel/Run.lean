module

public import NumLean.Kernel.Run.Buffers
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.Cached
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.InPlace
public import NumLean.Kernel.Run.InPlaceLemmas
public import NumLean.Kernel.Run.Independent
public import NumLean.Kernel.Run.IndependentLemmas
public import NumLean.Kernel.Run.Internal.ElemKernel
public import NumLean.Kernel.Run.Internal.ElemKernelInPlace
public import NumLean.Kernel.Run.Internal.GroupState
public import NumLean.Kernel.Run.Internal.Layout
public import NumLean.Kernel.Run.Internal.StoreKernel
public import NumLean.Kernel.Run.Internal.Stores
public import NumLean.Kernel.Run.Launch
public import NumLean.Kernel.Run.LaunchLemmas
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.Semantics
public import NumLean.Kernel.Run.SharedLemmas
public import NumLean.Kernel.Run.StoreKernel
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.Stores
public import NumLean.Kernel.Run.StoresLemmas

/-!
# Run: a kernel on tensors

The inputs of a launch (`AnyBuf`, `Ins`: NumLean tensors as buffers), lists of stores and their independence
(`Stores`), and the launch itself: `Kernel.evalTensor` (the reference), `Kernel.Independent` (the proposition a
launch demands), the class `KernelOps` (the two launches a backend implements, `launch` and `launchNew`) and
the launches defined over them, `Kernel.run`, `Kernel.runAll`, `Kernel.runInPlace`, `Kernel.runAllInPlace`;
and the launch of a per-element kernel as a launch of its kernel (`ElemKernel.runFlat`, with its independence proved once).

A launch into a fresh output is `Kernel.runNew`; a launch with a kernel object built once is `Kernel.built`
(every launch of a front type takes the object as an optional last argument: `StoreKernel.run … (K := k.built)`).
The store kernels are `StoreKernel out P`: an output of elements of the type `out` (reals by default, or small
arrays, with the update in place of a tensor of small arrays, `StoreKernel.runInPlaceArr`) and an optional
prelude `P` computed once per work item. `Cached`: the kernel objects of a family of kernels, built once.

`Layout`: NumLean's layouts as the integers of a launch (offsets, strides, the normalised axes of one or two
layouts, the strides of a vector and of a matrix) and the row-major tests that build nothing (`Layout.plain`,
`Layout.isRowMajor`), with the positions they give (`LayoutLemmas`); the operations of `Ops/`, `Host/` and
`Complex/` read their layouts through them.

The lemma files: `TensorLemmas` (the laws of the launches, race freedom, the state of a work-group step by step,
proved in `Internal/GroupState`), `StoreKernelLemmas`, `StoreKernel/RunLemmas`, `ElemKernelLemmas`,
`InPlaceLemmas`, `StoresLemmas`, `BuffersLemmas`, `SharedLemmas` (the stores of a step, one by one).
-/
