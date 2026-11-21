module

public import NumLean.Kernel.Run.Buffers
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.SharedLemmas
public import NumLean.Kernel.Run.Stores
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.Tensor
public import NumLean.Kernel.Run.TensorLemmas

/-!
# Run: a kernel on tensors

The inputs of a launch (`AnyBuf`, `Ins`: NumLean tensors as buffers), lists of stores and their independence
(`Stores`), and the launch itself: `Kernel.evalTensor` (the reference), `Kernel.Independent` (the proposition a
launch demands), the class `KernelOps` and `Kernel.run`, `Kernel.runAll`.
-/
