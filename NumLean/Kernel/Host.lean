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
* **`Ops` and `Ops/`: the compiled operations**, each equal to the operation of the same name in `Kernel/Ops/`
  (`…Lemmas`). `Ops` (updates, scatters, gathers through layouts), `Ops/Gemm` (the matrix product by tiles),
  `Ops/Gemv`, `Ops/Ger`, `Ops/Reduce` (the reductions in the order of the host), `Ops/AxpySelf`, `Ops/Direct` (the
  launches on the operands of one axis, a class with its instances in `Lib/Direct`), `Ops/Copy`, `Ops/Map`,
  `Ops/MapMax`, `Ops/ComplexMap`, `Ops/RealAction`; `ScatterAdd`, `MapCode`, `Complex/Ops`. The layout helpers
  they read (`Layout.leafStride`, `Layout.plain`, `Layout.isRowMajor`) are in `Kernel/Run/Layout.lean`.
* **The structures of the classes, and the instances.** `Ring` (`Host.tensorRingOps`: every method a compiled
  operation), `Tuning` (the tuning table; `Tuning/Built`: the table of the build), `Dispatch` (`Host.Choice`,
  `tensorRingOpsDispatch`: NumLean's loops or the compiled kernels, by the size of a call), `Auto` (the dispatch
  that **is** the instance `TensorRingOps` of `Float32` and `Float64`); `Complex/Ring`, `Complex/Auto`, `CopyAuto`
  (`TensorType`), `ScatterAdd`, `Complex/ScatterAdd`; `CsimpSwaps` (the code of the other float instances, every
  `@[csimp]` swap); `Model` (the scalar models of the float scalars).

## Reading one operation from the top: `A * B` at `Float64`

1. `Tensor/LinAlg.lean`: `matMul` is one call of `TensorRingOps.tensorGemmNew`.
2. `Auto`: the instance is `Host.tensorRingOpsAuto64`, the dispatch over the tables `gemmCodes64`, … (`Lib`).
3. `Dispatch`: `tensorRingOpsDispatch` runs NumLean's loop for a small product, the compiled structure otherwise.
4. `Ring`: `Host.tensorRingOps` has `tensorGemmNew := Host.gemmNewByTiles`.
5. `Ops/Gemm`: `gemmNewByTiles` picks a tile (`GemmCodes.pick`, `Codes`) and calls `Host.Ops.tiledAuto`, which
   launches `Host.Ops.tiledC` or, on packed panels of `B`, `Host.Ops.tiledCP`.
6. `Compiled/Fresh`, `Compiled/Code`: `Code.runNew` and `Code.run`, the launch of the compiled kernel of a tile.
7. `Compiled`: `Compiled.launch` asks the test of the launch and calls `Compiled.trustedCall`, whose compiled code
   is one call of the C of the kernel.
8. The kernel: `gemmTileC` (`Kernel/Lib/Gemm/TileC.lean`), compiled for the tile sizes in `Lib/GemmTile`.

What the product means is `Ops.gemmNewByBlocks` (`Kernel/Ops/Gemm.lean`); `Host.Lemmas.gemmNewByTiles_eq`
(`Ops/GemmLemmas`) says the two are the same tensor.
-/
