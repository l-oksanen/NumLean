module

public import NumLean.Kernel.Run.Buffers
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.Cached
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.InPlace
public import NumLean.Kernel.Run.InPlaceLemmas
public import NumLean.Kernel.Run.Internal.ElemKernel
public import NumLean.Kernel.Run.Internal.ElemKernelInPlace
public import NumLean.Kernel.Run.Internal.GroupState
public import NumLean.Kernel.Run.Internal.StoreKernel
public import NumLean.Kernel.Run.Internal.Stores
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.SharedLemmas
public import NumLean.Kernel.Run.StoreKernel
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.Stores
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.Tensor
public import NumLean.Kernel.Run.TensorLemmas

/-!
# Run: a kernel on tensors

The inputs of a launch (`AnyBuf`, `Ins`: NumLean tensors as buffers), lists of stores and their independence
(`Stores`), and the launch itself: `Kernel.evalTensor` (the reference), `Kernel.Independent` (the proposition a
launch demands), the class `KernelOps` (the two launches a backend implements, `launch` and `launchNew`) and
the launches defined over them, `Kernel.run`, `Kernel.runAll`, `Kernel.runInPlace`, `Kernel.runAllInPlace`; and the launch of a per-element kernel
as a launch of its kernel (`ElemKernel.runFlat`, with its independence proved once).

A launch into a fresh output is `Kernel.runNew`; a launch with a kernel object built once is `Kernel.built`
(every launch of a front type takes the object as an optional last argument: `StoreKernel.run … (K := k.built)`).
The store kernels are `StoreKernel out P`: an output of elements of the type `out` (reals by default, or small
arrays, with the update in place of a tensor of small arrays, `StoreKernel.runInPlaceArr`) and an optional
prelude `P` computed once per work item.
-/
