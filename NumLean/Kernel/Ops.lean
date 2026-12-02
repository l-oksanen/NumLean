module

public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Ops.AxpyLemmas
public import NumLean.Kernel.Ops.ComplexMap
public import NumLean.Kernel.Ops.ComplexMapLemmas
public import NumLean.Kernel.Ops.Copy
public import NumLean.Kernel.Ops.CopyLemmas
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.GemvLemmas
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.GerLemmas
public import NumLean.Kernel.Ops.Internal.Axpy
public import NumLean.Kernel.Ops.Internal.ComplexMap
public import NumLean.Kernel.Ops.Internal.Copy
public import NumLean.Kernel.Ops.Internal.Gemm
public import NumLean.Kernel.Ops.Internal.Gemv
public import NumLean.Kernel.Ops.Internal.Ger
public import NumLean.Kernel.Ops.Internal.Map
public import NumLean.Kernel.Ops.Internal.MapLayout
public import NumLean.Kernel.Ops.Internal.MapReduce
public import NumLean.Kernel.Ops.Internal.MapSum
public import NumLean.Kernel.Ops.Internal.Reduce
public import NumLean.Kernel.Ops.Internal.Scatter
public import NumLean.Kernel.Ops.Internal.ScatterAdd
public import NumLean.Kernel.Ops.Internal.ScatterAdd.Plan
public import NumLean.Kernel.Ops.Internal.Update
public import NumLean.Kernel.Ops.Map
public import NumLean.Kernel.Ops.MapLemmas
public import NumLean.Kernel.Ops.MapReduce
public import NumLean.Kernel.Ops.MapReduceLemmas
public import NumLean.Kernel.Ops.MapSum
public import NumLean.Kernel.Ops.MapSumLemmas
public import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Ops.ReduceDense
public import NumLean.Kernel.Ops.ReduceDenseLemmas
public import NumLean.Kernel.Ops.ReduceLemmas
public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Ops.ScatterAdd
public import NumLean.Kernel.Ops.ScatterAdd.Plan
public import NumLean.Kernel.Ops.ScatterAdd.PlanLemmas
public import NumLean.Kernel.Ops.ScatterAddLemmas
public import NumLean.Kernel.Ops.ScatterLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.UpdateLemmas

/-!
# Ops: the operations of NumLean's tensor classes, written with kernels

The operations of `TensorRingOps` (`Interface/TensorAlgebra.lean`) on tensors read through NumLean layouts of any
rank, each one launch (or a few) of a kernel of `Lib/`, with its entries in every model and its equality with
NumLean's operation over the reals (`Ops/*Lemmas.lean`). One public operation per strategy; the reference forms
the proofs go through (`…Ref`) are in `Ops/Internal/`.

| method | operation | strategy | who runs it |
|---|---|---|---|
| `tensorAxpy` | `axpy` (`Axpy.lean`) | one launch of `updN .axpy` over the normalised axes (`update`) | all: device structure, host model, host compiled (`Host.Ops.axpy`) |
| `tensorAxpySelf` | `axpySelf` (`Axpy.lean`) | one launch of `axpySelfN` in place, nothing gathered | all (`Host.Ops.axpySelf`) |
| `tensorScal` | `scal` (`Update.lean`) | one launch of `scalN` (one buffer) | all (`Host.Ops.scal`) |
| `tensorMul` | `mul` (`Update.lean`) | one launch of `updN .mul` (`update`) | all (`Host.Ops.mul`) |
| `tensorSum` | `sumByLanes G` (`Reduce.lean`) | `G` groups of `256` lanes, then one group; one launch for one group | device structure |
| | `sumByChunks` | one group of `16` lanes over consecutive entries | host model, host compiled (`Host.Ops.sumByChunks`) |
| `tensorDot` | `dotByLanes G`, `dotByChunks` (`Reduce.lean`) | as the sum | as the sum |
| `tensorGemvNew` | `gemvNewByLanes` (`Gemv.lean`) | one launch of `gemvLanesAN8` into a fresh output | device structure |
| | `gemvNewByChunks` | a matrix: one launch from the strides; else the rows of `gemvChunkN4`, scaled | host model, host compiled (`Host.Ops.gemvNewByChunks`) |
| `tensorGemv` | `gemvByLanes`, `gemvByChunks` (`Gemv.lean`) | the fresh product, then one launch into `y` (a matrix by chunks without `beta`: one launch) | as `tensorGemvNew` |
| `tensorGer` | `gerByEntry` (`Ger.lean`) | a matrix: one launch in place, a work item per entry; else `gerGathered` | device structure, host model |
| | `gerByRows` | a matrix: one launch in place, a work item per row or per column; else `gerGathered` | host compiled (`Host.Ops.gerByRows`), the same tensor |
| | `gerGathered` | the vectors gathered, one launch of `gerN` | the fallback of both |
| `tensorGemmNew` | `gemmNew` (`Gemm.lean`) | one launch of the register-blocked `gemmRegB` for any batch, the tile by the size | device structure, host model; the host compiles its own tiles (`Host.gemmNewByTiles`), the same tensor |
| `tensorGemm` | `gemm` (`Gemm.lean`) | `gemmNew`, then one launch into `C` | as `gemmNew` (`Host.gemmByTiles`) |

The device structure is `tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`), the host model
`Host.tensorRingOpsModel` (`Host/Ring.lean`): the device structure with the four reductions by chunks; the host
compiled structure `Host.tensorRingOps` is equal to the model (`Host.Lemmas.tensorRingOps_eq`).

Every update of a destination layout from an operand is one launch of the one family `updN op`
(`Lib/Update/Layout.lean`): `axpy`, `mul`, `copySliceR` through two layouts, and `scatterOp` (`Update.lean`), the
row-major operand as the layout `Layout.rowMajor`, for the scatters of a product into its destination.

The other files: `Scatter` (`scatterOpt`: a row-major tensor into a destination layout, `scatterOp .set` or
`scatterOp .xpby`), `ScatterAdd` (`scatterAddRed`: the ordered scatter-add of `TensorScatterAddOps`, one launch,
with its axis plan `ScatterAdd/Plan.lean`: which entries add into which destination), `Copy` (`copySliceR`,
`update .set`), `Map` (the operations of the other tensor classes), `MapReduce` (the gather of a tree, the folds of
the maximum), `MapSum` (the sum of a tree by lanes with the tree at the loads, `mapSumByLanes`: `sumByLanes` of the
gather without it). The layout helpers the operations share
(`Layout.axes2`, `Layout.leafStride`, `Layout.rowStride`, `Layout.colStride`, `Layout.plain`) are in
`Run/Layout.lean`.
-/
