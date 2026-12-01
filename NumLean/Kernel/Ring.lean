module

public import NumLean.Kernel.Ring.Internal.Entries
public import NumLean.Kernel.Ring.Internal.Lawful
public import NumLean.Kernel.Ring.Internal.Reduce
public import NumLean.Kernel.Ring.Internal.ReduceBound
public import NumLean.Kernel.Ring.Internal.RoundingGemm
public import NumLean.Kernel.Ring.Internal.RoundingReduce
public import NumLean.Kernel.Ring.Internal.RoundingUpdate
public import NumLean.Kernel.Ring.ReduceDenseLemmas
public import NumLean.Kernel.Ring.RoundingLemmas
public import NumLean.Kernel.Ring.TensorRingOps
public import NumLean.Kernel.Ring.TensorRingOpsLemmas

/-!
# Ring: `TensorRingOps` from the kernels

`tensorRingOpsOfKernels wide : TensorRingOps Rs R` (`TensorRingOps`): the tensor algebra interface of NumLean for a
real scalar `R` with `[KernelOps R]`, every method one of the operations of `Kernel/Ops/`; a definition, not an
instance. `TensorRingOpsLemmas`: it satisfies `LawfulTensorRingOps` over `ℝ` and
`LawfulRoundingTensorRingOps` for a scalar with `LawfulRoundingROps` where adding a zero is exact (`AddZeroExact`,
`NumLean/Rounding/Scalar.lean`: the IEEE floats and the exact models). `RoundingLemmas`: the rounding bounds of
every operation of `Kernel/Ops/` that a method of the structure, or of the host model, is (`Ops.Lemmas.…_error_le`).
`Internal/`: the invariants of a padded reduction, the lanes and the halving tree, the bounds of the reference
forms; `Internal/Lawful`: two lawful `TensorRingOps` are equal, and the generic instance is lawful on every
storage (used by the complex structures of `Complex/` and `Host/Complex/`).
-/
