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
rounding theorems; its scatter-add is `Ops.scatterAddRed`. Its element-wise maps (`TensorKernelOps`) are not yet
kernels of the language: they print the `MapExpr` with `MapExpr.toCExpr` into its own `kmap.cl` (below).

## Decisions that stand

* No `-march=native` in the lakefile: `-mfma -ffp-contract=off`; the wide tiles of the matrix product are chosen
  at run time (`@[kernel_extern (wide := …)]`).
* `LawfulTensorRingOps` is not wanted on the real floats: a kernel-backed instance promises
  `LawfulRoundingTensorRingOps` only, so kernels may fuse and choose the order of additions.
* One integer analysis (`Machine/`); a kernel that it cannot bound runs the semantics.
* A tuning table is like a compiler flag: read once when the program starts, fixed for the run; every variant is
  lawful, so a table can change only the last bits of a result within its bounds.
* Compiled code is found statically: the registry `HasCode` (decided, `kernel_backend_plan.md`, stage 2), no
  table keyed by the C text, no JIT.

## Open

* **The device backlog**: the speed of the generated kernels against the hand-written ones and cuBLAS, per
  operation and size, and what NumLean must change for it: NumLeanOpenCL's `ai/notes/kernel_benchmarks.md`.
* **The device reductions of the maps.** NumLeanOpenCL's `tensorMap`, `tensorZip` are kernels of the language
  (`Ops.map`, `Ops.zip` through layouts of any rank, `Lib/MapLayout.lean`); `tensorMapMax`/`tensorMapSum` still
  print the tree into the hand-written trees of `kmap.cl`: a kernel of the language for them needs the max tree as
  a theorem (equal to the left fold) and a sum whose order meets the admissibility of the device instance. Then
  `MapExpr.toCExpr` (`Interface/MapExpr/C.lean`) can go. Complex trees (`ComplexMapExpr`) have no kernel at all
  (the complex maps, `cmap`, still print the tree on the device and run NumLean's loops on the host).
* **The host's map-reductions** run NumLean's loops. Measured against the same left fold compiled as one work item
  (`Tensor.ofFnK`, `Benchmarks/Kernel/Host/MapBench.lean`): `mapSum` equal (the sequential sum is the bound),
  `mapMax` 6 to 7 times faster compiled (NumLean's loop of `ROps.max` costs 2 ns per entry, the C 0.3 ns), same bits.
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
