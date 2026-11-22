module

public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Lib.Gemm
public import NumLean.Kernel.Lib.GemmBatch
public import NumLean.Kernel.Lib.GemmBatchLemmas
public import NumLean.Kernel.Lib.GemmLemmas
public import NumLean.Kernel.Lib.GemmRegB
public import NumLean.Kernel.Lib.GemmRegBLemmas
public import NumLean.Kernel.Lib.GemmTile
public import NumLean.Kernel.Lib.GemmTileLemmas
public import NumLean.Kernel.Lib.GemmTileRun
public import NumLean.Kernel.Lib.GemvLanesA
public import NumLean.Kernel.Lib.GemvLanesALemmas
public import NumLean.Kernel.Lib.GemvMat
public import NumLean.Kernel.Lib.GemvMatLemmas
public import NumLean.Kernel.Lib.GemvMatSet
public import NumLean.Kernel.Lib.GemvMatSetLemmas
public import NumLean.Kernel.Lib.GerRows
public import NumLean.Kernel.Lib.GerRowsLemmas
public import NumLean.Kernel.Lib.IVec
public import NumLean.Kernel.Lib.IVecLemmas
public import NumLean.Kernel.Lib.Internal.Gather
public import NumLean.Kernel.Lib.Internal.GemmBatch
public import NumLean.Kernel.Lib.Internal.GemmRegB
public import NumLean.Kernel.Lib.Internal.GemmTile
public import NumLean.Kernel.Lib.Internal.GemmTileC
public import NumLean.Kernel.Lib.Internal.GemmTileRun
public import NumLean.Kernel.Lib.Internal.GemmTiled
public import NumLean.Kernel.Lib.Internal.GemmTiles
public import NumLean.Kernel.Lib.Internal.GemvLanesA
public import NumLean.Kernel.Lib.Internal.GemvMat
public import NumLean.Kernel.Lib.Internal.GemvMatSet
public import NumLean.Kernel.Lib.Internal.GerRows
public import NumLean.Kernel.Lib.Internal.Map
public import NumLean.Kernel.Lib.Internal.Reduce
public import NumLean.Kernel.Lib.Internal.ReduceChunk
public import NumLean.Kernel.Lib.Internal.ReduceN
public import NumLean.Kernel.Lib.Internal.ReduceReal
public import NumLean.Kernel.Lib.Internal.ReduceRun
public import NumLean.Kernel.Lib.Internal.ScatterRed
public import NumLean.Kernel.Lib.Internal.Update
public import NumLean.Kernel.Lib.Internal.Update.Layout
public import NumLean.Kernel.Lib.LinAlg
public import NumLean.Kernel.Lib.Map
public import NumLean.Kernel.Lib.MapLemmas
public import NumLean.Kernel.Lib.Reduce
public import NumLean.Kernel.Lib.ReduceChunk
public import NumLean.Kernel.Lib.ReduceChunkLemmas
public import NumLean.Kernel.Lib.ReduceLemmas
public import NumLean.Kernel.Lib.ReduceN
public import NumLean.Kernel.Lib.ReduceNLemmas
public import NumLean.Kernel.Lib.ReduceRealLemmas
public import NumLean.Kernel.Lib.ReduceRun
public import NumLean.Kernel.Lib.ReduceRunLemmas
public import NumLean.Kernel.Lib.ScatterRed
public import NumLean.Kernel.Lib.ScatterRedLemmas
public import NumLean.Kernel.Lib.Tanh
public import NumLean.Kernel.Lib.UInt
public import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Lib.Update.Layout
public import NumLean.Kernel.Lib.Update.LayoutLemmas
public import NumLean.Kernel.Lib.UpdateLemmas

/-!
# Lib: functions to call from kernels

Kernel functions with a specification, an implementation in the kernel notation and a proof (`LinAlg`: `matmul`,
`matvec`, `transpose`, `outer`, `eye`, `det`, `inv`), and primitives (`UInt`: unsigned integers with modular
arithmetic; `IVec`: small arrays of integers; `Fma`), and kernels with their proofs: the matrix product as a
work-group program (`Gemm`), the sum as a fixed tree (`Reduce`).

The kernels through layouts of any rank that the operations of `Ops/` launch:

| file | kernels |
|---|---|
| `Update/Layout` | `updN op r` (`y[ypos] := op.eval c y[ypos] x[xpos]`, `op` one of `axpy`, `mul`, `set`, `xpby`: every update of a destination layout from an operand), `scalN r` (one buffer), `axpySelfN r` (one buffer, two layouts), `gerN r` |
| `Update` | the strided kernels of one axis: `scalS`, `gerS` |
| `Gather` | `gatherN r`: the entries of a layout, row-major |
| `ScatterRed` | `scatterRedN p`: the ordered scatter-add |
| `ReduceN`, `ReduceChunk`, `GemvLanesA` | the reductions by lanes (`sumLanesN8`, …) and by chunks (`sumChunkN4`, …) |

A family of kernels indexed by the number of axes builds the kernels of the ranks `0, …, 8` once, in a table
(`Run/Cached.lean`): `X.built r` (for a store or per-element kernel `X r`) or `X r` (for a kernel) is the same
object at every call.
-/
