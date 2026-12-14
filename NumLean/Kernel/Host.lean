/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Auto
public import NumLean.Kernel.Host.AutoLemmas
public import NumLean.Kernel.Host.Codes
public import NumLean.Kernel.Host.Compiled
public import NumLean.Kernel.Host.Compiled.Code
public import NumLean.Kernel.Host.Compiled.CodeLemmas
public import NumLean.Kernel.Host.Compiled.Fresh
public import NumLean.Kernel.Host.Compiled.FreshLemmas
public import NumLean.Kernel.Host.Compiled.Kernels
public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Kernel.Host.Compiled.Registry
public import NumLean.Kernel.Host.Compiled.RegistryLemmas
public import NumLean.Kernel.Host.CompiledLemmas
public import NumLean.Kernel.Host.Complex.Auto
public import NumLean.Kernel.Host.Complex.AutoLemmas
public import NumLean.Kernel.Host.Complex.Ops
public import NumLean.Kernel.Host.Complex.OpsLemmas
public import NumLean.Kernel.Host.Complex.Ring
public import NumLean.Kernel.Host.Complex.RingLemmas
public import NumLean.Kernel.Host.Complex.ScatterAdd
public import NumLean.Kernel.Host.Complex.ScatterAddLemmas
public import NumLean.Kernel.Host.CopyAuto
public import NumLean.Kernel.Host.CopyAutoLemmas
public import NumLean.Kernel.Host.CsimpSwaps
public import NumLean.Kernel.Host.Dispatch
public import NumLean.Kernel.Host.DispatchLemmas
public import NumLean.Kernel.Host.Extern.Args
public import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Host.Extern.Par
public import NumLean.Kernel.Host.Extern.TestText
public import NumLean.Kernel.Host.Extern.Text
public import NumLean.Kernel.Host.Internal.ComplexScatterAdd
public import NumLean.Kernel.Host.Internal.Dispatch
public import NumLean.Kernel.Host.Internal.GemmFast
public import NumLean.Kernel.Host.Internal.Test
public import NumLean.Kernel.Host.Jit
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.AxpySelf
public import NumLean.Kernel.Host.Lib.Complex
public import NumLean.Kernel.Host.Lib.ComplexStrip
public import NumLean.Kernel.Host.Lib.Direct
public import NumLean.Kernel.Host.Lib.Gemm
public import NumLean.Kernel.Host.Lib.GemmTile
public import NumLean.Kernel.Host.Lib.GemvCol
public import NumLean.Kernel.Host.Lib.GemvMat
public import NumLean.Kernel.Host.Lib.GerRows
public import NumLean.Kernel.Host.Lib.RealAction
public import NumLean.Kernel.Host.Lib.RealActionLemmas
public import NumLean.Kernel.Host.Lib.ReduceChunk
public import NumLean.Kernel.Host.Lib.ScatterRed
public import NumLean.Kernel.Host.Lib.Update
public import NumLean.Kernel.Host.MapAuto
public import NumLean.Kernel.Host.MapAutoLemmas
public import NumLean.Kernel.Host.MapCode
public import NumLean.Kernel.Host.Model
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Host.Ops.AxpySelf
public import NumLean.Kernel.Host.Ops.AxpySelfLemmas
public import NumLean.Kernel.Host.Ops.ComplexMap
public import NumLean.Kernel.Host.Ops.ComplexMapLemmas
public import NumLean.Kernel.Host.Ops.Copy
public import NumLean.Kernel.Host.Ops.CopyLemmas
public import NumLean.Kernel.Host.Ops.Direct
public import NumLean.Kernel.Host.Ops.DirectLemmas
public import NumLean.Kernel.Host.Ops.Gemm
public import NumLean.Kernel.Host.Ops.GemmLemmas
public import NumLean.Kernel.Host.Ops.Gemv
public import NumLean.Kernel.Host.Ops.GemvLemmas
public import NumLean.Kernel.Host.Ops.Ger
public import NumLean.Kernel.Host.Ops.GerLemmas
public import NumLean.Kernel.Host.Ops.Map
public import NumLean.Kernel.Host.Ops.MapLemmas
public import NumLean.Kernel.Host.Ops.MapMax
public import NumLean.Kernel.Host.Ops.MapMaxLemmas
public import NumLean.Kernel.Host.Ops.RealAction
public import NumLean.Kernel.Host.Ops.RealActionLemmas
public import NumLean.Kernel.Host.Ops.Reduce
public import NumLean.Kernel.Host.Ops.ReduceLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Host.RingLemmas
public import NumLean.Kernel.Host.ScatterAdd
public import NumLean.Kernel.Host.ScatterAddLemmas
public import NumLean.Kernel.Host.Test
public import NumLean.Kernel.Host.TestLemmas
public import NumLean.Kernel.Host.Tuning
public import NumLean.Kernel.Host.Tuning.Built

/-!
# Host: kernels compiled to C on the host, and the instances of the float scalars

`Kernel/Host/` is **the compiled side** of the kernel language on the host. `Kernel/Ops/` says what an operation
is, as a launch through `KernelOps`; here a copy of the operation launches compiled C, and a theorem says the two
are the same tensor (the table of `Kernel/Ops.lean` has a row per class method).

The map of the folder, from the C upward.

* **`Extern/`: how a kernel becomes a C function.** `Attr` is `@[kernel_extern]`, which compiles a kernel constant
  (or the members of a family) into the C that Lean generates for the module; `Text` is the text of the inline
  `extern` (around `Kernel.toHostC` of `Kernel/Codegen/`), `Args` the arguments read from a launch, `TestText` the
  test of a launch as straight-line code, `Par` the pool of threads.
* **`Test`: the test of a launch** (`Host.Plan.test`): whether the C may run, with which integers, with or without
  bounds tests.
* **`Compiled` and `Compiled/`: a compiled kernel and its launches**, each logically the reference semantics.
  `Compiled` has `Host.Compiled` and the one trusted declaration, `Host.Compiled.trustedCall`; `Compiled/Code` has
  `Host.Code k R` (the kernel in the type) and `Host.Family`; `Compiled/Fresh` the launch into a fresh output on
  memory that is not initialised; `Compiled/Kernels` the launches of store kernels and per-element kernels;
  `Compiled/Registry` compiled code found by instance search (`HasCode`).
* **`Lib/`, `Codes`, `Lib`: the kernels of the library and their code.** `Lib/` has the `@[kernel_extern]` tags;
  `Codes` the structures of compiled code that the operations take; `Lib` their values at `Float32` and `Float64`.
* **`Ops` and `Ops/`: the compiled operations**, each equal to an operation of `Kernel/Ops/` (the lemma file next
  to it). `Ops` (updates, scatters, gathers through layouts), `Ops/Gemm` (the matrix product by tiles),
  `Ops/Gemv`, `Ops/Ger`, `Ops/Reduce` (the reductions in the order of the host), `Ops/AxpySelf`, `Ops/Direct` (the
  launches on the operands of one axis, a class with its instances in `Lib/Direct`), `Ops/Copy`, `Ops/Map`,
  `Ops/MapMax`, `Ops/ComplexMap`, `Ops/RealAction`; `ScatterAdd`, `MapCode`, `Complex/Ops`. The layout helpers
  they read (`Layout.leafStride`, `Layout.plain`, `Layout.isRowMajor`) are in `Kernel/Run/Layout.lean`.
* **`Jit` and `Jit/`: kernels compiled at run time**, for code generic in the scalar at `Float32` and `Float64`
  (`docs/design/host-jit.md`). `Jit/Text` the text of a kernel and its key; `Jit/System` the compiler, the cache,
  the locks, the loading; `Jit/Launch` the launch of a kernel compiled at run time; `Jit/Map` the
  maps of the instances `TensorKernelOps` above their floor; `Jit/KernelOps` the host's `KernelOps` at the float
  scalars; `Jit/Entry` the C that reads and tests a launch; `Jit/Register` the kernels compiled with a
  module; `Jit/Precompile` (`@[jit_precompile]`) and `Jit/Collect` those that a declaration launches.
* **The structures of the classes, and the instances.** `Ring` (`Host.tensorRingOps`: every method a compiled
  operation; `Host.tensorRingOpsSpec`: the launches through `KernelOps` it is equal to), `Tuning` (the tuning
  table; `Tuning/Built`: the table of the build), `Dispatch` (`Host.Choice`, `tensorRingOpsDispatch`: NumLean's
  loops or the compiled kernels, by the size of a call), `Auto` (`Host.tensorRingOpsAuto`, the dispatch that
  **is** the instance `TensorRingOps` of `Float32` and `Float64`; `Host.tensorRingOpsAutoSpec`, what it is equal
  to); `MapAuto` (the instances `TensorKernelOps` of `Float32` and `Float64`; lawful: `MapAutoLemmas`);
  `Complex/Ring`, `Complex/Auto`, `CopyAuto` (`TensorType`), `ScatterAdd`, `Complex/ScatterAdd`; `CsimpSwaps`
  (the code of the other float instances, every `@[csimp]` swap); `Model` (the scalar models of the float
  scalars).

## Names on the two sides

* A compiled operation that copies an operation of `Kernel/Ops/` launch for launch is in the namespace `Host.Ops`
  under the same name and takes the compiled code as its first arguments: `Host.Ops.axpy L` for `Ops.axpy`.
  The theorem `Host.Ops.Lemmas.axpy_eq` says `Host.Ops.axpy L … = Ops.axpy …`, through any instance of
  `KernelOps`. In `Host.Ops.Lemmas`, `X_eq` means "the compiled `X` is the specification". A form `XDirect` is
  the compiled `X` by a launch on the operands for a shape of one axis (`axpyDirect_eq`).
* A compiled operation with a strategy of its own, and every dispatch `…Auto`, is in the namespace `Host`, with its
  theorems in `Host.Lemmas`. The pairs whose names differ:

  | `Kernel/Ops/` | `Kernel/Host/` | joined by |
  |---|---|---|
  | `Ops.gemmNew`, `Ops.gemm` | `Host.gemmNewByTiles`, `Host.gemmByTiles` | `Host.Lemmas.gemmNewByTiles_eq`, `gemmByTiles_eq` |
  | `Ops.gerByEntry` (in the specification structure) | `Host.Ops.gerByRows` | `Host.Ops.Lemmas.gerByRows_eq` and `Ops.Lemmas.gerByEntry_eq_gerByRows` |
  | `Ops.map`, `Ops.zip` | `Host.mapRunFn₁`, `Host.mapRunFn₂` | `Host.Lemmas.toVector_mapRunFn₁`, `toVector_mapRunFn₂` (the law of the class) |
  | `Ops.cmap`, `Ops.czip` | `Host.cmapRunFn₁`, `Host.czipRunFn₂` | `Host.Lemmas.toVector_cmapRunFn₁`, `toVector_czipRunFn₂` |
  | `Ops.mapMax` | `Host.mapMaxCompiled` | `Host.Lemmas.mapMaxCompiled_eq` (the fold of the law) |
  | `Ops.scatterAdd` | `Host.Ops.scatterRedWith` | `Host.Ops.Lemmas.scatterRedWith_eq` |
  | `Layout.gather` | `Host.Ops.gather` | `Host.Ops.Lemmas.gather_eq` |

* A theorem `Host.Lemmas.…Auto_eq` about a dispatch says something else: the dispatch is NumLean's loop
  (`copySliceAuto_eq`, `scatterAddAuto_eq`, `mapMaxAuto_eq`), or the dispatch over the compiled structure is the
  dispatch over the specification (`tensorRingOpsAuto_eq`).
* On the specification side, `Ops.Lemmas.X_eq` relates two operations of `Kernel/Ops/` (`gerByRows_eq`: it is
  `gerGathered`; `mapSumByLanes_eq`; `gemvNewMat_eq`), and `X_eq_tensorY` is the equality with the class method
  over `ℝ`.

## How the instances of the float scalars are declared

Three ways, by what the compiled code may promise:

* `TensorRingOps`: the dispatch itself is the instance, `attribute [instance]` on `Host.tensorRingOpsAuto32`,
  `tensorRingOpsAuto64` (`Auto`). The compiled kernels fuse and reorder, so the dispatch is not equal to the
  generic loops and cannot replace them by `@[csimp]`.
* `TensorType` and `TensorScatterAddOps`: the generic instance under a name (`Interface/Host/Float.lean`), and a
  `@[csimp]` theorem that swaps its code for the dispatch of the host (`CsimpSwaps`: `Host.tensorTypeAuto64` of
  `CopyAuto`, `Host.tensorScatterAddOpsAuto64` of `ScatterAdd`). The dispatch is equal to the generic instance.
* `TensorKernelOps`: a plain `instance` (`instTensorKernelOpsF64`, `instTensorKernelOpsF32`, `MapAuto`).

## Reading one operation from the top

### A matrix product: `A * B` at `Float64`

1. `Tensor/LinAlg.lean`: `matMul` is one call of `TensorRingOps.tensorGemmNew`.
2. `Auto`: the instance is `Host.tensorRingOpsAuto64`, the dispatch over the tables `gemmCodes64`, … (`Lib`).
3. `Dispatch`: `tensorRingOpsDispatch` runs NumLean's loop for a small product, the compiled structure otherwise.
4. `Ring`: `Host.tensorRingOps` has `tensorGemmNew := Host.gemmNewByTiles`.
5. `Ops/Gemm`: `gemmNewByTiles` picks a tile (`GemmCodes.pick`, `Codes`), reads each operand through its offset and
   strides where it is (`Host.Ops.matSource`, `Layout.matStrides`; gathered only when a group of axes is not one
   axis) and calls `Host.Ops.tiledAuto`, which launches `Host.Ops.tiledC` (one launch over the tiles of every
   matrix of a batch, `B` in place) or, on packed panels of `B` (`gemmPackB`, any strides), `Host.Ops.tiledCP`
   (one matrix) or `Host.Ops.tiledPanels` (a batch, or a strided `A`).
6. `Compiled/Fresh`, `Compiled/Code`: `Code.runNew` and `Code.run`, the launch of the compiled kernel of a tile.
7. `Compiled`: `Compiled.launch` asks the test of the launch and calls `Compiled.trustedCall`, whose compiled code
   is one call of the C of the kernel.
8. The kernel: `gemmTileC` (`Kernel/Lib/Gemm/TileC.lean`), compiled for the tile sizes in `Lib/GemmTile`. A
   product smaller than a tile runs `gemmEntryA` (`Host.Ops.entries`), a batch of such products `gemmBatch`
   (`Kernel/Lib/Gemm/Entry.lean`, `Lib/Gemm`). The dispatch decides a batch of matrices with room for a tile
   as one of its matrices (`Host.mulSmall`), so such a batch has the bits of its matrices multiplied one by one; a
   batch of matrices without room for a tile runs the generic loop (`gemmBatch` is slower there).

What the product means is the plain `Ops.gemmNew` (`Kernel/Ops/Gemm.lean`): one launch of `gemmBatch`, an entry
per work item. `Host.Lemmas.gemmNewByTiles_eq` (`Ops/GemmLemmas`) says the two are the same tensor.

### An update: `Axpy.axpy a x y` at `Float64`

1. `Tensor/Algebra/Ops.lean`: the update is one call of `TensorRingOps.tensorAxpy` on the flat storages, through
   `Layout.id`.
2. `Auto`, `Dispatch`: the instance `Host.tensorRingOpsAuto64` runs NumLean's loop for a small call, the compiled
   structure otherwise.
3. `Ring`: `Host.tensorRingOps` has `tensorAxpy := Host.Ops.axpyDirect`.
4. `Ops/Direct`: for a shape of one axis that one thread runs, `axpyDirect` is `Direct.axpyLeaf`: the launch on
   the operands that `@[kernel_extern]` wrote for the member of `updN .axpy` with one axis (`Lib/Direct`), the
   straight-line test and one call of the C (`Compiled.runOnOperands`, `Compiled.trustedCall`). Otherwise it is
   `Host.Ops.axpy`.
5. `Ops`: `Host.Ops.axpy L` is `Host.Ops.update .axpy L.updAxpy`, which normalises the axes once and launches the
   family (`Host.Ops.updateWith`).
6. `Compiled/Kernels`, `Compiled/Code`: `Family.runInPlaceStoreKernel`, `Family.runInPlace`, `Code.runInPlace`:
   the compiled member for the number of axes, in place.
7. `Compiled`: `Compiled.runInPlace` is `Compiled.launch`, which calls `Compiled.trustedCall`.
8. The kernel: `updN .axpy r` (`Kernel/Lib/Update/Layout.lean`), compiled as the family `updN.axpy` in
   `Lib/Update`.

What the update means is `Ops.axpy`, which is `Ops.update .axpy` (`Kernel/Ops/Update.lean`).
`Host.Ops.Lemmas.axpyDirect_eq` and `axpy_eq` (`Ops/DirectLemmas`, `OpsLemmas`) say they are the same tensor.

### A reduction: `x.dot y` at `Float64`

1. `Tensor/LinAlg.lean`: `Tensor.dot` is one call of `TensorRingOps.tensorDot`.
2. `Auto`, `Dispatch`, `Ring`: as above; `Host.tensorRingOps` has `tensorDot` the entry `0` of
   `Host.Ops.dotByChunksDirect`.
3. `Ops/Direct`: for a shape of one axis, `dotByChunksDirect` is `Direct.dotLeaf`, the launch on the operands of
   the member of `dotChunkN4` with one axis. Otherwise it is `Host.Ops.dotByChunksDense`.
4. `Ops/Reduce`: `dotByChunksDense` reads a matrix stored by columns as its contiguous range and calls
   `Host.Ops.dotByChunks`, which launches the family `ChunkCodes.dotChunkN4` (`Family.run`, `Code.run`,
   `Compiled.launch`, `Compiled.trustedCall`).
5. The kernel: `dotChunkN4` (`Kernel/Lib/Reduce/Chunk.lean`), compiled in `Lib/ReduceChunk`.

What the dot product means on the host is `Ops.dotByChunksDense` (`Kernel/Ops/ReduceDense.lean`), over
`Ops.dotByChunks` (`Kernel/Ops/Reduce.lean`). `Host.Ops.Lemmas.dotByChunksDirect_eq` (`Ops/DirectLemmas`) says the
two are the same tensor. A device adds in another order (`Ops.dotByLanes`): a reduction promises the rounding
laws, not the bits.

### A map: `x.map f` at `Float64`

1. `Tensor/Operations.lean`: `Tensor.map f x` has two arguments that tactics fill: `compile_map` finds the tree
   `k` of `f` (`IsMap₁ k params f`), and `map_code` finds its code `c : MapCode₁ (Buffer Float64) k`
   (`Interface/TensorKernel.lean`). It calls `TensorKernelOps.tensorMapCode c f`.
2. `MapCode`: inside a declaration, `map_code` declares the family `MapExpr.mapFam k`, compiles its member for one
   axis with `@[kernel_extern]`, and finds the instance `instMapCode₁Float64`, whose run is `Host.mapRunFn₁`.
3. `Ops/Map`: `mapRunFn₁` launches the compiled member of the family in place (`StoreKernel.runInPlaceHost`,
   `Compiled/Kernels`, then `Compiled.launch` and `Compiled.trustedCall`) from the floor of the tuning key `map`
   on. Below the floor, or without a member for the number of axes, it calls `TensorKernelOps.tensorMap f`.
4. `MapAuto`: that method of the instance `instTensorKernelOpsF64` is `Host.Jit.mapB` (`Jit/Map`): below the floor
   `Buffer.tensorMap f`, NumLean's loop of the Lean function `f`; from the floor on the kernel of the tree compiled
   by the JIT when it has one, the loop otherwise. Both are the loop (`Host.Jit.Lemmas.mapB_eq_impl`).
5. The kernel: `MapExpr.mapN k r` (`Kernel/Lib/MapLayout.lean`).

What the map means is `Ops.map` (`Kernel/Ops/Map.lean`): one launch of `MapExpr.mapN k`. Both it and the run of
the host are `Vector.tensorMap f` (`Ops.Lemmas.toVector_map`, `Host.Lemmas.toVector_mapRunFn₁`).

### `copySlice` and the scatter-add at `Float64`

* `TensorType.copySlice`: the instance is `instTensorTypeBufferFloat64` (`Interface/Host/Float.lean`), the generic
  one. Its code is swapped by `@[csimp]` (`CsimpSwaps`) for `Host.tensorTypeAuto64` (`CopyAuto`), whose
  `copySlice` is the dispatch `Host.copySliceAuto` (`Ops/Copy`): NumLean's loop for a small call or one axis,
  else the compiled launch `Host.Ops.updateWith .set` of the family `updN.set` (`Lib/Update`), the launch of
  `Host.Ops.copySlice`. It means `Ops.copySlice` (`Host.Ops.Lemmas.copySlice_eq`), and the dispatch is NumLean's
  loop (`Host.Lemmas.copySliceAuto_eq`).
* `TensorScatterAddOps.tensorScatterAdd`: the instance is `instTensorScatterAddOpsBufferFloat64`
  (`Interface/Host/Float.lean`). Its code is swapped (`CsimpSwaps`) for `Host.tensorScatterAddOpsAuto64`
  (`ScatterAdd`), whose method is the dispatch `Host.scatterAddAuto`: NumLean's loop for a small call or when the
  plan does not apply (`ScatterAdd.ok`), else `Host.Ops.scatterRedWith` (the family `scatterRedN` of
  `Lib/ScatterRed`). It means `Ops.scatterAdd` (`Host.Ops.Lemmas.scatterRedWith_eq`), and the dispatch is
  NumLean's loop (`Host.Lemmas.scatterAddAuto_eq`).
-/
