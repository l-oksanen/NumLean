module

public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Ops.AxpyLemmas
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.GerLemmas
public import NumLean.Kernel.Ops.Internal.Axpy
public import NumLean.Kernel.Ops.Internal.Ger
public import NumLean.Kernel.Ops.Internal.Reduce
public import NumLean.Kernel.Ops.Internal.Scatter
public import NumLean.Kernel.Ops.Internal.Update
public import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Ops.ReduceLemmas
public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Ops.ScatterLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.UpdateLemmas

/-!
# Ops: the operations of NumLean's tensor classes, written with kernels

The operations of `TensorRingOps` (`Interface/TensorAlgebra.lean`) on tensors read through NumLean layouts of any
rank, each one launch (or a few) of a kernel of `Lib/`, with its entries in every model and its equality with
NumLean's operation over the reals: `Axpy` (`axpyR`), `Update` (`scalR`, `mulR`, `axpySelfR`), `Scatter`, `Ger`
(`gerR`), `Reduce` (`sumR`).
-/
