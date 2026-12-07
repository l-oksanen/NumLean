/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

The structure a device backend instantiates, its laws, and the rounding bounds of the operations of `Kernel/Ops/`.

* `TensorRingOps`: `tensorRingOpsByLanes tune : TensorRingOps Rs R`, the tensor algebra interface of NumLean for a
  real scalar `R` with `[KernelOps R]`. Every method is an operation of `Kernel/Ops/` in the strategy for a
  device (reductions by lanes, the matrix product by blocks), chosen by the device tuning `tune : DeviceTune`. A
  definition, not an instance.
* `TensorRingOpsLemmas`: its laws. Over `ℝ` it is every lawful `TensorRingOps`
  (`Lemmas.tensorRingOpsByLanes_real_eq`), and it satisfies `LawfulRoundingTensorRingOps` for a scalar with
  `LawfulRoundingROps` where adding a zero is exact (`Lemmas.lawfulRoundingTensorRingOps`).
* `RoundingLemmas`, `ReduceDenseLemmas`: the rounding bounds of the operations of `Kernel/Ops/`
  (`Ops.Lemmas.axpy_error_le`, …), for every strategy. The device structure takes its rounding laws from them, and
  so does the specification structure of the host, `Host.tensorRingOpsSpec` (`Host/Ring.lean`,
  `Host/RingLemmas.lean`). The hypothesis that adding a zero is exact (`AddZeroExact`) is explained in
  `RoundingLemmas`.
* `Internal/`: the invariants of a padded reduction, through the lanes and the halving tree; the bounds of the
  plain operations and of the forms `…Ref`. `Internal/Lawful`: two lawful `TensorRingOps` are equal, and the
  generic instance is lawful on every storage (used by the complex structures of `Complex/` and `Host/Complex/`).
-/
