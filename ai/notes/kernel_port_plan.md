# The kernel language in NumLean: the current state and what is open

The kernel language of NumLeanKernel was ported into NumLean as `NumLean/Kernel/` (namespace `NumLean.KernelLang`)
in November 2026; the history of the port is in git (this note replaced the port plan). The design notes of two
parts are `ai/notes/kernel_backend_plan.md` (the tuning tables, the registry `HasCode`) and
`ai/notes/kernel_compile_plan.md` (`compile_ofFn`, `Tensor.ofFnK`); the measurements of the host are
`ai/notes/kernel_host_benchmarks.md`, the changes made for the speed of the device `ai/notes/kernel_device_parity.md`.

## What `Kernel/` is

One kernel shape: a `Kernel` is a signature (parameters, input buffers, typed outputs), the shape of a work-group
and a program `Prog` of steps run by every work item, with a meaning in every model of the scalar (`ℝ`, the
floats, the device scalars). Per-element kernels (`ElemKernel`) and store kernels (`StoreKernel`) are front types
that compile to it. The folders, in import order (the umbrella `NumLean/Kernel.lean` has one line each):

* `IR/`: the tree and its semantics, the functions and primitives of kernels (`KFun`, `Prim`), Hoare triples
  (`WP`, `vcgen`); `Notation/`: `kernel%`, `kernel_fn`.
* `Run/`: a kernel on tensors: the inputs of a launch, the reference `Kernel.evalTensor`, the side conditions
  (`Kernel.Independent`, in-place, `Kernel.Covers`), **the class `KernelOps R` of a backend** (the two launches
  `launch`, `launchNew`, each equal to the reference: a backend is lawful by construction) with the interpreter as
  the default instance (`instKernelOpsDefault`), and NumLean's layouts as the integers of a launch.
* `Machine/`: the semantics on machine integers, one polynomial bound of the integers of a kernel
  (`Kernel.bound`, `Kernel.width`) and the conditions under which every load and store of a launch is in bounds
  (`Kernel.launchInBounds`), with their soundness. The interval analysis of NumLeanKernel was dropped.
* `Lib/`: kernels with their proofs, by family (updates, gathers and scatters, reductions, matrix products, the
  kernel of an element-wise map `MapExpr.elemKernel`) and the functions to call from kernels.
* `Ops/`: the operations of `TensorRingOps`, `TensorScatterAddOps` and `TensorType.copySlice` on tensors through
  layouts, each a launch (or a few) of `Lib/` through any `KernelOps`, each with its equality with NumLean's
  specification; `Ring/`: `tensorRingOpsOfKernels`, the `TensorRingOps` of a real scalar from them, with
  `LawfulRoundingTensorRingOps`; `Complex/`: complex scalars as `real[2]`, `Cx.tensorRingOps` (the order of the
  specification, every law of `LawfulTensorRingOps`) and `Cx.tensorRingOpsLanes` (parallel reductions, the
  rounding law).
* `Scatter/`: writes through index maps (relations, their transposes, access patterns), for NumLeanAD.
* `OfFn.lean`, `OfFn/`: `Tensor.ofFnK` and the tactic `compile_ofFn`, the body of a lambda translated to a kernel.
* `Codegen/`: the arguments of a launch (`Kernel.launchSig`), a small C tree, the lowering, two dialects and the
  printers `Kernel.toHostC` (GNU C) and `Kernel.toOpenCL`.
* `Tuning.lean`: the tuning tables of the backends (`NUMLEAN_TUNING`, `NUMLEAN_TUNING_<BACKEND>`,
  `lake exe numleanTune`).
* `Host/`: the host backend (below).

The tree of an element-wise map, `MapExpr` with `compile_map`, is not part of the language: it is the argument of
the classes of `Interface/` and lives in `NumLean/Interface/MapExpr/`.

## How a call reaches compiled code

**On the host.** `@[kernel_extern]` (`Kernel/Host/Attr.lean`) on a kernel constant `X` prints its C
(`Kernel.toHostC`) into the C of the module as an inline `extern`, and declares `X.host32`, `X.host64`
(`Host.Code`, `Host.Family`) and the launches on the operands. A launch tests at run time whether the C may run
(`Host.Plan.test`: the integers fit the machine integers, and whether the bounds tests can be dropped) and calls it;
otherwise it runs the semantics. Logically every launch is the reference semantics; the one trusted statement is
`Host.Compiled.store` (`AGENTS.md`, "Trusted run-time code").

The kernels of the library are compiled at `Float32` and `Float64` (`Kernel/Host/Lib/`), and the operations of
`Kernel/Host/` call them (`Host.tensorRingOps`, each operation proved equal to its operation of `Kernel/Ops/`). The
instances of the float scalars choose per call, by the tuning table of the run (`Host.Tuning.current`), between
NumLean's loops and the compiled operations:

* `TensorRingOps (Buffer Float32) Float32`, `… Float64`: the instances **are** the dispatches
  `Host.tensorRingOpsAuto32`, `…64` (`Kernel/Host/Auto.lean`). The two branches round differently (the kernels fuse
  and sum by chunks), so only the rounding laws are promised.
* The complex `TensorRingOps`, `TensorScatterAddOps`, `TensorType` and the real action on `Complex64`: the
  instances are NumLean's generic instances under names (`Interface/Host/Float.lean`), and their code is replaced
  by `@[csimp]` with dispatches proved equal to them (`Kernel/Host/Code.lean`): no bit depends on the choice.

`#eval` runs the same code as a program: the library is a shared library that Lake loads (`precompileLibrary`).
`Tensor.ofFnK` at `Float32`/`Float64` declares its kernel and compiles it with `@[kernel_extern]` at the call site.

**On a device.** A backend gives `KernelOps (CL K)`: NumLeanOpenCL prints `Kernel.toOpenCL` once per kernel and
launches it (`NumLeanOpenCL/Kernel/Run.lean`). Its instances of `TensorRingOps` are NumLean's
`tensorRingOpsOfKernels` (real) and `Cx.tensorRingOpsLanes` (complex) over that instance, with NumLean's
rounding theorems; its scatter-add is `Ops.scatterAddRed`. Its element-wise maps and map-reductions
(`TensorKernelOps`, `ComplexTensorKernelOps`) are kernels of the language (`Lib/MapLayout.lean`, `Lib/ComplexMap.lean`,
`Lib/MapReduce.lean`, below); NumLean has no C printer of trees any more (`MapExpr.toCExpr` was removed: the
hand-written reference kernels of NumLeanOpenCL print the trees with a printer of their own).

## Decisions that stand

* No `-march=native` in the lakefile: `-mfma -ffp-contract=off`; the wide tiles of the matrix product are chosen
  at run time (`@[kernel_extern (wide := …)]`).
* `LawfulTensorRingOps` is not wanted on the real floats: a kernel-backed instance promises
  `LawfulRoundingTensorRingOps` only, so kernels may fuse and choose the order of additions.
* One integer analysis (`Machine/`); a kernel that it cannot bound runs the semantics.
* A tuning table is like a compiler flag: read once when the program starts, fixed for the run; every variant is
  lawful, so a table can change only the last bits of a result within its bounds. Its schedules (threads) change no
  bit at all, and `NUMLEAN_THREADS` is inert.
* Compiled code is found statically: the registry `HasCode` (decided, `kernel_backend_plan.md`, stage 2), no
  table keyed by the C text, no JIT.

## Open

* **Done: primitives with preconditions and proof-carrying launches (branch `plan/prim-preconditions`,
  2026-11-26; `kernel_prim_preconditions_plan.md`).** `Prim.pre?`, the launch obligation `Kernel.CallsPre`, the
  bound and in-bounds analyses sound under it; `Lib.floorIn lo hi` (`LibOp.truncI32`, `floorI32`: one `(int)`
  conversion, no clamp, the literal result range for both analyses); `Host.Code.runAtPre`, `runPre`,
  `runInPlacePre`, `runAtIn` (the caller's in-bounds proofs, gap 21), `Family.runPre`, `runInPlacePre`;
  `KernelOps.launchPre`/`launchNewPre` with defaults; `@[kernel_extern]` emits `X.hasPre_eq` and
  `X.callsPre_of_loads`. G2P micro-bench: see the Phase 4 table of the plan. Open: **NumLeanOpenCL** must refuse
  `k.hasPre` in its `launch`/`launchNew` (semantics with a message) and override `launchPre`/`launchNewPre` with
  its compiled text before SciLeanAMR runs a `floorIn` kernel on a device; `Family.runAtPre`/`runAtIn` (add with a
  caller); a run-time `hi` argument of `floorIn` (only if a kernel needs it); `sub_floorIn_exact` needs a law of
  `LawfulRoundingROps` that small integers cast exactly. Merged with the parallel host kernels (2026-11-30): every
  launch of `Host.Compiled` but `runAtIn` is one `Compiled.launch`, whose type carries `store`'s clauses (4) (in
  place), (6) (the launch obligation) and (7) (the team word only for an independent launch); `runPre` and
  `runInPlacePre` take a team word like `run` and `runInPlace`, at `Compiled`, `Code` and `Family`. Then: the
  fresh-output launch with the proof, `Code.runNewPre`, `Family.runNewPre` (`Host/Fresh.lean`, on uninitialised
  memory like `runNew`; its obligation is `Kernel.Lemmas.evalTensor_init_irrel`), and the `…Pre_eq_run`/
  `…Pre_eq_runInPlace` lemmas of `Code` and `Family`.
* **Parallel host kernels: stage 1 done (branch `par`, 2026-11-24).** The pool `c/numlean_par.c` (fork-join,
  launch slots with generations, a budget of threads, futex parking, `pthread_atfork`, topology from sysfs with an
  injectable root for tests), `@[kernel_extern (parallel := true)]` (a driver per text and an exported body of a
  range of groups, `Host.driverText`, `Host.bodyText`, `Kernel.lowerHostRange`), the team word in `Host.Call` and
  clause (7) of `Host.Compiled.store`, the schedules of the tuning table (format 2: `par` lines with two end points,
  a `machine` line), and the matrix product's tiles, packed tiles and panels on the pool from `gemm fast`'s floor.
  Later stages:
  * **Stage 2: done (branch `parallel-host`, 2026-11-27).** Cache affinity in the pool (a fixed range per
    participant and the same worker per index: an update of 17-67 MB on 16 threads 3 times faster than with one
    shared counter). `parallel := true` on the rows of the matrix-vector products (`gemvMat…`, `gemvCol32`,
    `gemvChunkN4`), the element-wise families (`updN.*`, `scalN`, `scalS`, `gerN`, `gatherN`, `axpySelfN`,
    `scatterRedN`, `cupdN.*`), the rank-one update (`gerRowsK`, `gerColsK`), the complex strips (`cgemmStrip…`,
    `cgemvStrip…`), the maps and zips of `compile_map`, and the real action of `Complex64`. The team of a
    memory-bound launch grows with its work (`Host.teamPer`: the floor of the memory-bound end point read as the
    work per thread; `gemv fast` 65536 multiply-adds, `axpy fast` 32768 `Float64` / 65536 `Float32` entries); the
    complex strips use `teamOf` with the compute-bound end point of `gemm fast`. A one-axis call that several
    threads run takes the launch through its layout (the launches on the operands stay serial, out of line), and the
    dispatch takes the compiled kernel when several threads run a call (`Host.parWorth`). Measured
    (`kernel_host_benchmarks.md`, stage 2): 2.5-14 times from `10^5`-`10^6` entries on, `gemv` 2000 12-16 times,
    nothing slower within 3 %. Left: the arithmetic intensity / cost per entry (a column-major update through two
    axes is bound by its walk, not by memory: its share per thread should be in time), the tuner of these schedules
    (`numleanTune` measures `gemm`'s only; the others are the defaults), the fork-join cost of the pool at 16 threads
    (5-9 µs against 2 µs for OpenMP: compare-and-swap loops on the recruiting and entry words), and the launches not
    on the pool: the complex gather (`runArrE`), the untiling of the strips, the complex products by rows or entries
    (the fall-backs below a strip), `gemmBatch`, and the reductions (stage 4).
  * **Stage 3: done (branch `parallel-host`, 2026-11-26).** The matrix product by regime (`Host.TileCodes.parallel`:
    the entries `gemmPackPar`, a footprint of `B` in percent of the L3 cache of a domain, `Host.Par.l3Bytes`, and
    `gemmRowBlockPar`; serial products keep `gemmPack`, `gemmRowBlock`); the tuner measures the schedules of the
    product (`gemm fast` compute end point, `gemmPack fast` memory end point) and both regimes, unpinned on a coarse
    grid of teams, its serial phase in a child pinned to one core, and refuses a loaded machine; the tiles and the
    panels launch into fresh outputs without a fill (`Gemm.Lemmas.tileC_covers`, `tileCP_covers`, `packB_covers`).
    Measured and rejected (`kernel_host_benchmarks.md`, stage 3): the serial text inline in the driver of a parallel
    kernel (1 % at `n = 64` for twice the C), recruiting from the caller's L3 domain and pinning the workers (up to
    1.57 times for teams of one domain on cached data, but 0.72 for team 8 at `n = 512` and up to 11 % lost by the
    full team). The spin time (done, 2026-11-26): a worker spins about twice the average of its own idle times
    below 200 µs, else 2 µs (was a fixed 50 µs: the same speed, a seventh of the CPU burnt after long gaps;
    `kernel_host_benchmarks.md`, "The spin time of the pool's workers"). Left: recruiting by domain for launches
    that do not get the full team (concurrent launches, stage 2's memory-bound kernels), with a rule that knows the
    bandwidth of a CCD.
  * **Stage 4**: sums and dot products by a fixed number of groups (the bits change once, within the rounding law,
    and then not with the threads).

* **The device backlog**: the speed of the generated kernels against the hand-written ones and cuBLAS, per
  operation and size, and what NumLean must change for it: NumLeanOpenCL's `ai/notes/kernel_benchmarks.md`.
* **Done: complex maps and map-reductions as kernels (branch `cmaps`, 2026-11-23).**
  * `Lib/ComplexMap.lean`: the two-sorted tree on pairs `real[2]` (`ComplexMapExpr.evalP`), its body in
    continuation-passing style (one local per node), `ComplexMapExpr.cmapN` (in place through layouts) and
    `RealMapExpr.rgmapN` (a real tree of complex entries into a fresh output); `ComplexPairMapArith` (negation,
    division `z * w⁻¹`, `cabs` = the scaled hypot of `Complex64.abs`, operation by operation) with instances at
    `Complex64`, `Complex32` and the device scalars. The tests of `cabs` are two primitives of the library,
    `LibOp.isNaN` (`x != x`), `LibOp.isInf` (`x - x != x - x && x == x`); `1 / 0` is `Float.inf` by `decide`.
    `Ops.cmap`, `Ops.czip`: exactly `Vector.tensorMap f`, `Vector.tensorZip f` (`Ops/ComplexMapLemmas.lean`).
  * `Lib/MapReduce.lean`: `gmapN` (gather), `maxN` (the left fold of `ROps.max` by one work item), `maxSegN` (the
    fold of a segment per work item). `Ops.mapMaxR` is exactly the fold of the law of `tensorMapMax`;
    `Ops.mapMaxSeg`, `mapMaxSeg2` (one or two levels of segments) are that fold **when `ROps.max` is associative**,
    which NumLeanOpenCL proves for its device scalars from Lean's model of the floats (`Spec/MaxFloat32.lean`).
  * Host: `Tensor.cmap`, `czipWith` take `CMapCode₁`, `CMapCode₂ := by map_code` (compiled at the call site at
    `Complex32`, `Complex64`, floor `4096`); `maxEntry`, `minEntry` at `Float32`, `Float64` run the compiled folds
    of the library from `512` entries (`Host/MapMax.lean`: the instances `instTensorKernelOpsF64`, `…F32` recognise
    the trees `var 0`, `neg (var 0)` at run time), same bits, 7–9 times faster at `10^5`–`10^6`.
  * The kernel tables of a tree are lazy (`LazyCached`): where the tree reaches a launch as a value (a method of
    an instance) only the kernel of the rank of the call is built.
* **Open: the host's complex map-reductions** (`cmapMax`, `cmapSum`) run NumLean's loops; a compiled `cmapMax` of
  `cabs` would gain about what the compiled map of `cabs` gains (2.8 times at `10^6`), the call site compile of a
  reduction (a `map_code` for the reductions) is not built: only `maxEntry`, `minEntry` have compiled code on the host.
* **Done: the device's fused map-sum (fourth pass).** `Ops.mapSumByLanes G k params xs xmap`
  (`Ops/MapSum.lean`): the lanes of `sumByLanes` with the tree evaluated at the loads (`MapExpr.sumLanesN`,
  `Lib/MapSum.lean`), the same tensor as `sumByLanes G (gmap k params xs xmap) (Layout.id _)`
  (`Ops.Lemmas.mapSumByLanes_eq`): NumLeanOpenCL's `tensorMapSum` runs it with unchanged theorems. `Float32`
  `exp (v - c)` at `10^7 + 1`: 629 → 37 µs (hand-written 29). Open: the complex `cmapSum` (its real tree of pairs is
  a body of statements, not one expression, so the lanes need an update by a statement) and the fold of the
  maximum by segments, whose work items walk consecutive entries (2.7–3.2 times the hand-written tree; coalesced
  loads keep the left fold only if a group stages its block in shared memory and every work item folds its segment
  there).
* **NumLeanAD on a device**: its device test (`Tests/NumLeanADKernelDevice.lean`, not a default target) still
  imports the former `NumLeanKernelOpenCL`; it is not ported to NumLeanOpenCL's `KernelOps`.
* **`Ty.width` and `Ty.outWidth`** (`IR/Basic.lean`, `IR/ElemKernel.lean`) are two widths of an element type;
  the host test reads the first, the outputs the second. One should go.
* **The 32-bit index text** computes an index with the wrap of the semantics and is not vectorised; the host runs
  the 64-bit text (`kernel_host_benchmarks.md`, "The integers of the C").
* **Fresh outputs on the host**: the per-element launches run without a fill (`Host.Code.runNew`, `Host/Fresh.lean`,
  on memory that is not initialised: `Buffer.withUninit`); the others (`Host.Compiled.zeroT`: the tiles of the
  matrix product, the launches on the operands of `@[kernel_extern]`) start from zeros, which is now one `memset`
  (`Buffer.replicate`), not a loop. The tiles of the matrix product have no `Covers` proof yet.
* **`AddZeroExact`** is a hypothesis of the rounding theorems of `Ring/` (and of the device instances); it could
  be a field of `LawfulRoundingROps`, which every instance can prove.
* `copyGather`, `copySliceSelf`, `swapSliceSelf` and the complex `TensorType` run NumLean's loops.
