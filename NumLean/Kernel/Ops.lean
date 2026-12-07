/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.ComplexMap
public import NumLean.Kernel.Ops.ComplexMapLemmas
public import NumLean.Kernel.Ops.DeviceTune
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.GemmBlocks
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.GemvLemmas
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.GerLemmas
public import NumLean.Kernel.Ops.Internal.ComplexMap
public import NumLean.Kernel.Ops.Internal.Gemm
public import NumLean.Kernel.Ops.Internal.Gemv
public import NumLean.Kernel.Ops.Internal.Ger
public import NumLean.Kernel.Ops.Internal.Map
public import NumLean.Kernel.Ops.Internal.MapLayout
public import NumLean.Kernel.Ops.Internal.MapReduce
public import NumLean.Kernel.Ops.Internal.MapSum
public import NumLean.Kernel.Ops.Internal.Reduce
public import NumLean.Kernel.Ops.Internal.ScatterAdd
public import NumLean.Kernel.Ops.Internal.ScatterAdd.Plan
public import NumLean.Kernel.Ops.Internal.Update
public import NumLean.Kernel.Ops.Internal.UpdateImpl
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
public import NumLean.Kernel.Ops.ScatterAdd
public import NumLean.Kernel.Ops.ScatterAdd.Plan
public import NumLean.Kernel.Ops.ScatterAdd.PlanLemmas
public import NumLean.Kernel.Ops.ScatterAddLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.UpdateLemmas

/-!
# Ops: the operations of NumLean's tensor classes, written with kernels

`Kernel/Ops/` is **the specification side** of the kernel backends. Every operation that a method of a tensor class
needs is written here as a launch of a kernel of `Kernel/Lib/` through the class `KernelOps`
(`Kernel/Run/Launch.lean`: the interpreter, or a backend), on tensors read through NumLean's layouts of any rank.
The lemma files state what each operation computes: its entries in every model, and over `ℝ` its equality with the
method of the class. `Kernel/Host/` is the compiled side: a copy of each operation whose launches run compiled C,
proved equal to the operation here.

A reader meets three kinds of definition:

* the plain operation (`axpy`, `scal`, `gemmNew`, `mapMax`, `scatterAdd`, …): the simplest launch that computes
  the method. It is what the method means.
* a named strategy (`…ByLanes`, `…ByChunks`, `…ByChunksDense`, `…ByBlocks`, `gerByEntry`, `gerByRows`,
  `mapMaxSeg`): the same operation arranged for a kind of machine. A strategy of a product (`gemmNewByBlocks`,
  `gerByRows`) is equal to the plain operation in every model. The reductions (`tensorSum`, `tensorDot`,
  `tensorGemv`, `tensorGemvNew`) have no plain form: their strategies add in different orders, are equal over `ℝ`,
  and each has the rounding bounds of the class (`Ring/RoundingLemmas.lean`).
* a definition of `Ops/Internal/`: either the run-time body of a plain operation, swapped in by `@[csimp]`
  (`Ops.Internal.updateImpl`, `Ops.Internal.scalImpl`, `Ops/Internal/UpdateImpl.lean`), or a form `…Ref` with
  extra arguments that a proof goes through (`Ops.sumRef`, `Ops.dotRef`, `Ops.gemvNewRef`, `Ops.axpySelfRef`, …:
  the launch into a given tensor of zeros, or by a gather). No structure calls a form `…Ref`.

Three structures use the operations:

* the device structure `tensorRingOpsByLanes tune` (`Ring/TensorRingOps.lean`): what a device backend
  instantiates;
* the host specification `Host.tensorRingOpsSpec` (`Host/Ring.lean`): the launches through `KernelOps` that
  the compiled structure is equal to;
* the compiled structure `Host.tensorRingOps K` (`Host/Ring.lean`), equal to the host specification
  (`Host.Lemmas.tensorRingOps_eq`).

## The methods

Operations are in the namespace `Ops` and the files of `Kernel/Ops/`; the compiled column names files of
`Kernel/Host/`.

| method | operation | strategies, and who runs what | compiled on the host | the lemma that joins them |
|---|---|---|---|---|
| `tensorAxpy` | `axpy` (`Update.lean`): `update .axpy` | both structures | `Host.Ops.axpy` (`Ops.lean`), `Host.Ops.axpyDirect` (`Ops/Direct.lean`) | `Host.Ops.Lemmas.axpy_eq`, `axpyDirect_eq` |
| `tensorAxpySelf` | `axpySelf` (`Update.lean`) | both | `Host.Ops.axpySelf` (`Ops/AxpySelf.lean`), `axpySelfDirect` | `Host.Ops.Lemmas.axpySelf_eq`, `axpySelfDirect_eq` |
| `tensorScal` | `scal` (`Update.lean`) | both | `Host.Ops.scal`, `scalDirect` | `Host.Ops.Lemmas.scal_eq`, `scalDirect_eq` |
| `tensorMul` | `mul` (`Update.lean`): `update .mul` | both | `Host.Ops.mul`, `mulDirect` | `Host.Ops.Lemmas.mul_eq`, `mulDirect_eq` |
| `tensorSum` | no plain form | `sumByLanes G` (`Reduce.lean`): device. `sumByChunks` (`Reduce.lean`), and `sumByChunksDense` (`ReduceDense.lean`: a matrix stored by columns as its contiguous range): host specification | `Host.Ops.sumByChunksDense` (`Ops/Reduce.lean`), `sumByChunksDirect` | `Host.Ops.Lemmas.sumByChunksDense_eq`, `sumByChunksDirect_eq` |
| `tensorDot` | no plain form | `dotByLanes G`: device. `dotByChunks`, `dotByChunksDense`: host specification | `Host.Ops.dotByChunksDense`, `dotByChunksDirect` | `Host.Ops.Lemmas.dotByChunksDense_eq`, `dotByChunksDirect_eq` |
| `tensorGemvNew` | no plain form | `gemvNewByLanes` (`Gemv.lean`): device. `gemvNewByChunks`: host specification | `Host.Ops.gemvNewByChunks` (`Ops/Gemv.lean`) | `Host.Ops.Lemmas.gemvNewByChunks_eq` |
| `tensorGemv` | no plain form | `gemvByLanes`: device. `gemvByChunks`: host specification | `Host.Ops.gemvByChunks` | `Host.Ops.Lemmas.gemvByChunks_eq` |
| `tensorGer` | `gerGathered` (`Ger.lean`) | `gerByEntry`: device and host specification. `gerByRows`: what the host compiles. All three are one tensor (`Ops.Lemmas.gerByEntry_eq`, `gerByRows_eq`, `gerByEntry_eq_gerByRows`) | `Host.Ops.gerByRows` (`Ops/Ger.lean`), `gerByRowsDirect` | `Host.Ops.Lemmas.gerByRows_eq`, `gerByRowsDirect_eq` |
| `tensorGemmNew` | `gemmNew` (`Gemm.lean`): host specification | `gemmNewByBlocks tune` (`GemmBlocks.lean`): device, equal to `gemmNew` (`Ops.Lemmas.gemmNewByBlocks_eq_gemmNew`) | `Host.gemmNewByTiles` (`Ops/Gemm.lean`) | `Host.Lemmas.gemmNewByTiles_eq` |
| `tensorGemm` | `gemm` (`Gemm.lean`): host specification | `gemmByBlocks tune`: device (`Ops.Lemmas.gemmByBlocks_eq_gemm`) | `Host.gemmByTiles` | `Host.Lemmas.gemmByTiles_eq` |
| `TensorType.copySlice` | `copySlice` (`Update.lean`): `update .set` | | `Host.Ops.copySlice`, and the dispatch `Host.copySliceAuto` (`Ops/Copy.lean`) | `Host.Ops.Lemmas.copySlice_eq`; `Host.Lemmas.copySliceAuto_eq` (the dispatch is NumLean's loop) |
| `TensorKernelOps.tensorMap`, `tensorZip` | `map`, `zip` through layouts; `mapAll`, `zipAll` on tensors read whole (`Map.lean`) | | `Host.mapRunFn₁`, `mapRunFn₂`; `Host.mapAll`, `zipAll` (`Ops/Map.lean`) | `Host.Lemmas.toVector_mapRunFn₁`, `toVector_mapRunFn₂` (the law of the class, as `Ops.Lemmas.toVector_map`); `Host.Lemmas.mapAll_eq`, `zipAll_eq` |
| `TensorKernelOps.tensorMapMax` | `mapMax` (`MapReduce.lean`) | `mapMaxSeg`, `mapMaxSeg2`: a device; the fold of the law when `ROps.max` is associative (`Ops.Lemmas.mapMaxSeg_eq_foldl`) | `Host.mapMaxCompiled`, and the dispatch `Host.mapMaxAuto` (`Ops/MapMax.lean`) | `Host.Lemmas.mapMaxCompiled_eq`, `mapMaxAuto_eq` (the fold of the law, as `Ops.Lemmas.mapMax_eq_foldl`) |
| `TensorKernelOps.tensorMapSum` | `sumByLanes` of `gatherMap` (`MapReduce.lean`) | `mapSumByLanes G` (`MapSum.lean`), equal to it (`Ops.Lemmas.mapSumByLanes_eq`): a device | none: the host runs NumLean's loop | |
| `ComplexTensorKernelOps.tensorMap`, `tensorZip` | `cmap`, `czip` (`ComplexMap.lean`) | | `Host.cmapRunFn₁`, `czipRunFn₂` (`Ops/ComplexMap.lean`) | `Host.Lemmas.toVector_cmapRunFn₁`, `toVector_czipRunFn₂` |
| `ComplexTensorKernelOps.tensorMapMax`, `tensorMapSum` | `gatherRealMap` (`ComplexMap.lean`), then a real reduction | a device | none | |
| `TensorScatterAddOps.tensorScatterAdd` | `scatterAdd` (`ScatterAdd.lean`), when its plan applies (`ScatterAdd.ok`, `ScatterAdd/Plan.lean`) | | `Host.Ops.scatterRedWith`, and the dispatch `Host.scatterAddAuto` (`ScatterAdd.lean`) | `Host.Ops.Lemmas.scatterRedWith_eq`; `Host.Lemmas.scatterAddAuto_eq` (the dispatch is NumLean's loop) |

The classes are `TensorRingOps` (`Interface/TensorAlgebra.lean`, the first eleven rows), `TensorType`
(`Interface/TensorType.lean`; its other methods have no kernel operation), `TensorKernelOps`
(`Interface/TensorKernel.lean`), `ComplexTensorKernelOps` (`Interface/ComplexTensorKernel.lean`) and
`TensorScatterAddOps` (`Interface/TensorScatter.lean`). The tensor algebra of a complex scalar is in
`Kernel/Complex/`.

A compiled operation `…Direct` is the compiled operation of the same name for a shape of one axis, by a launch on
the operands (`Host/Ops/Direct.lean`). A dispatch `…Auto` chooses between NumLean's loop and the compiled launch
by the size of the call.

## The files

* `Update.lean`: the updates in place: `update` and its instances `axpy`, `mul`, `copySlice`; `axpySelf`; `scal`,
  `scalAll`; `scatterOp` and `scatterSet`, `scatterXpby`, `scatterOpt`, which put a row-major result into a
  destination layout.
* `Gemm.lean`: the plain matrix product. `GemmBlocks.lean`: the product by register-blocked tiles, for a device.
  `DeviceTune.lean`: the numbers a device backend tunes (`DeviceTune`).
* `Gemv.lean`, `Ger.lean`: the matrix-vector product and the rank-one update.
* `Reduce.lean`, `ReduceDense.lean`: the sum and the dot product.
* `Map.lean`, `MapReduce.lean`, `MapSum.lean`, `ComplexMap.lean`: element-wise maps and their reductions.
* `ScatterAdd.lean`, `ScatterAdd/Plan.lean`: the ordered scatter-add and its plan.
* A lemma file (`UpdateLemmas.lean`, …) next to each file: the theorems, in the namespace `Ops.Lemmas`.
  `Internal/`: their proofs, in the namespace `Ops.Internal`, the run-time bodies and the forms `…Ref`.

The layout helpers the operations share (`Layout.grid2`, `Layout.ints2`, `Layout.axes2`, `Layout.leafStride`,
`Layout.rowStride`, `Layout.colStride`, `Layout.plain`) are in `Kernel/Run/Layout.lean`.
-/
