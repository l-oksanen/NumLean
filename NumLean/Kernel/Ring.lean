module

public import NumLean.Kernel.Ring.Internal.AddZeroExact
public import NumLean.Kernel.Ring.Internal.Entries
public import NumLean.Kernel.Ring.Internal.Exact
public import NumLean.Kernel.Ring.Internal.Lawful
public import NumLean.Kernel.Ring.Internal.Reduce
public import NumLean.Kernel.Ring.Internal.ReduceBound
public import NumLean.Kernel.Ring.Internal.ReduceChunk
public import NumLean.Kernel.Ring.Internal.Rounding
public import NumLean.Kernel.Ring.Internal.RoundingD
public import NumLean.Kernel.Ring.Internal.RoundingReduce
public import NumLean.Kernel.Ring.ReduceBound
public import NumLean.Kernel.Ring.ReduceChunkLemmas
public import NumLean.Kernel.Ring.TensorRingOps
public import NumLean.Kernel.Ring.TensorRingOpsLemmas

/-!
# Ring: `TensorRingOps` from the kernels

`tensorRingOpsOfKernels : TensorRingOps Rs R` (`TensorRingOps`): the tensor algebra interface of NumLean for a
real scalar `R` with `[KernelOps R]`, every method one of the operations of `Kernel/Ops/`; a definition, not an
instance. `TensorRingOpsLemmas`: it satisfies `LawfulTensorRingOps` over `ℝ` and
`LawfulRoundingTensorRingOps` for a scalar with `LawfulRoundingROps` where adding a zero is exact
(`ReduceBound`: `AddZeroExact`, which holds for the IEEE floats and the exact models, and the invariants of a
padded reduction).
-/
