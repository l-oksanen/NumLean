module

public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Ops.AxpyLemmas
public import NumLean.Kernel.Ops.AxpySelf
public import NumLean.Kernel.Ops.AxpySelfLemmas
public import NumLean.Kernel.Ops.Copy
public import NumLean.Kernel.Ops.CopyLemmas
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.GemmD
public import NumLean.Kernel.Ops.GemmDLemmas
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.GemvD
public import NumLean.Kernel.Ops.GemvDLemmas
public import NumLean.Kernel.Ops.GemvLemmas
public import NumLean.Kernel.Ops.GemvMat
public import NumLean.Kernel.Ops.GemvMatLemmas
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.GerE
public import NumLean.Kernel.Ops.GerELemmas
public import NumLean.Kernel.Ops.GerLemmas
public import NumLean.Kernel.Ops.GerRows
public import NumLean.Kernel.Ops.GerRowsLemmas
public import NumLean.Kernel.Ops.Internal.Axpy
public import NumLean.Kernel.Ops.Internal.AxpySelf
public import NumLean.Kernel.Ops.Internal.Copy
public import NumLean.Kernel.Ops.Internal.Gemm
public import NumLean.Kernel.Ops.Internal.GemmD
public import NumLean.Kernel.Ops.Internal.Gemv
public import NumLean.Kernel.Ops.Internal.GemvD
public import NumLean.Kernel.Ops.Internal.GemvMat
public import NumLean.Kernel.Ops.Internal.Ger
public import NumLean.Kernel.Ops.Internal.GerE
public import NumLean.Kernel.Ops.Internal.GerRows
public import NumLean.Kernel.Ops.Internal.Map
public import NumLean.Kernel.Ops.Internal.Once
public import NumLean.Kernel.Ops.Internal.Reduce
public import NumLean.Kernel.Ops.Internal.ReduceChunk
public import NumLean.Kernel.Ops.Internal.ReduceD
public import NumLean.Kernel.Ops.Internal.Scatter
public import NumLean.Kernel.Ops.Internal.ScatterAdd
public import NumLean.Kernel.Ops.Internal.Update
public import NumLean.Kernel.Ops.Map
public import NumLean.Kernel.Ops.MapLemmas
public import NumLean.Kernel.Ops.Once
public import NumLean.Kernel.Ops.OnceLemmas
public import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Ops.ReduceChunk
public import NumLean.Kernel.Ops.ReduceChunkLemmas
public import NumLean.Kernel.Ops.ReduceD
public import NumLean.Kernel.Ops.ReduceDLemmas
public import NumLean.Kernel.Ops.ReduceLemmas
public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Ops.ScatterAdd
public import NumLean.Kernel.Ops.ScatterAddLemmas
public import NumLean.Kernel.Ops.ScatterLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.UpdateLemmas

/-!
# Ops: the operations of NumLean's tensor classes, written with kernels

The operations of `TensorRingOps` (`Interface/TensorAlgebra.lean`) on tensors read through NumLean layouts of any
rank, each one launch (or a few) of a kernel of `Lib/`, with its entries in every model and its equality with
NumLean's operation over the reals: `Axpy` (`axpyR`), `Update` (`scalR`, `mulR`, `axpySelfR`), `Scatter`, `Ger`
(`gerR`), `Reduce` (`sumR`), `Gemm` (`gemmNewR`, `gemmR`: gather, the batched product, scatter), `Gemv`
(`gemvR`, `dotR`).
-/
