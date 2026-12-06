# Kernel backends: tuning tables and the generic launch

Status: stage 1 (the tuning tables) is merged into `kernel-port` (2026-11-22) and in the library
(`NumLean/Kernel/Tuning.lean`, `NumLean/Kernel/Host/Tuning.lean`, `Tools/Tune/Host.lean`). Stage 2 (the registry
`HasCode` of compiled code, decided below) is built (branch `maps`, 2026-11-22; "Stage 2: built" below).

## The decisions (from the discussion with the user)

* **A tuning table is like a compiler flag.** It is read once when the program starts and fixed for the run. The
  same machine with the same setting computes the same bits in every run; two machines or two settings may compute
  different bits. Nothing is tuned inside a pure call: tuning is a separate program that writes a file.
* **Every backend tunes itself, per device** (the CPU host; OpenCL on an NVIDIA GPU; OpenCL on a CPU driver, …).
  A backend owns the type of its table (its keys and variants); the files, the settings and the command line are
  shared.
* Settings: `NUMLEAN_TUNING_<BACKEND>`, else `NUMLEAN_TUNING`: `default` (or unset), `native` (the file of this
  device in `~/.cache/numlean`, the default when there is none), or a path (a directory laid out like the cache, or
  a file). The fallback is called `default`; no claim of bit-exactness across machines is made for it (libm
  differs; NumLean will ship its own elementary functions later).
* `TensorRingOps` stays a fixed class (users may give a higher-priority hand-tuned instance). It is not derived
  from the generic launch.
* The shape of a call is part of the key: the class of the layouts and the work (size) of the call.

## What is built (stage 1: tuning, no JIT)

* `NumLean/Kernel/Tuning.lean`: the backend-independent part. `Tuning.Spec T` (name, format version, default
  table, parse, print), `Tuning.setting`, `Tuning.load spec device`, `Tuning.nativePath`, `Tuning.Tuner` (devices
  and a measurement), `Tuning.main` (the command line of the tuners).
* `NumLean/Kernel/Host/Tuning.lean`: the table of the host. Keys: method of `TensorRingOps` × class of the layouts
  (`fast`, `strided`, `many`, `other`); value: breakpoints `work:variant` (`0` generic loop, `1` compiled kernel);
  a floor per method so that a small call is decided by one comparison. The measured thresholds moved here
  (`Host.Tuning.thresholdsOne`, `thresholdsStrided`, `thresholdsMany`); `Host.Tuning.Tables.default` is made from them. `Host.Tuning.current` is an `initialize` (an
  opaque constant for the logic; no `unsafe`, no `implemented_by`).
* `NumLean/Kernel/Host/Auto.lean`: `Host.Choice.ofTable`; `choice32`, `choice64` read `Host.Tuning.current`.
  Nothing in the proofs changed: the dispatch was already lawful for every decision.
* `Tools/Tune/Host.lean`, `Tools/NumLeanTune.lean`, `lake exe numleanTune [--out DIR] [--print] [BACKEND…]`: the
  tuner of the host measures generic vs compiled for every method and the classes `fast`, `strided` (all methods),
  `many`, `other` (vector methods), at both precisions; about 25 s. It lives outside the library for now because it
  uses the layouts of `Benchmarks/Kernel/Host/TableLayouts.lean`.
* `Tests/Kernel/Host/Tuning.lean` (in `lake test`): the default tables make **the same decisions as the old
  thresholds**, for every method, around every threshold, on contiguous, strided, multi-axis, column-major,
  matrix, sub-matrix, batched layouts; the text format; the errors; the files.

### Measurements (Ryzen 9 9950X3D, core 5/7, load 3–6)

* With a tuned file, `sum` through a strided layout of 10 000 `Float64` goes from 3.7 µs to 2.7 µs (the default
  thresholds never send a strided sum to the compiled kernel). The tuner also opens `axpy`, `scal`, `mul`,
  `axpySelf` through column-major layouts to the compiled kernels from 8–130 thousand entries (`Float32`).
* The cost of the table at the smallest sizes (4 entries, `Float64`, against the literal thresholds before):
  +0.5 ns on `sum`, `axpy`, `scal`, `gemv`, `ger`; +6 ns on a 4×4 `gemm` (43 ns). The decision was then a call of
  `Table.below` (not inlined, the table borrowed; now `Table.floor` and the inlined `belowFloor`): an early version that inlined it counted the references of the
  table on every call, and a `for` loop in `Breaks.variant` allocated a closure; both are gone. The `gemm`
  difference is not understood yet.

## Stage 2: the generic launch — findings and the open choice

**`KernelOps R` (`Kernel/Run/Tensor.lean`) already is the generic launch**: `run k params ins gdims init h` with
the law `run_eq : … = k.evalTensor …`, and `runInPlace`, `runAll`, `runAllInPlace`, … The host has only the
interpreter instance (`instKernelOpsDefault`); a device backend gives its own. So the redesign of
`TensorKernelOps` is: its methods become kernels launched through `KernelOps` (the map, the zip, the reductions
are kernels; `compile_map`/`ofFnK` give the kernel and its proof), and the class of fixed methods goes away.

What is missing on the host is **a launch of an arbitrary kernel that runs compiled code when there is some** (the
"specialised, already tuned kernels" of the discussion). The obstacle is the identity of a kernel at run time:
`Kernel` has no decidable equality (a primitive, `Prim`, holds its meaning as a function), and a compiled kernel
`Host.Code k R` carries the proof `c.k = k`. Three ways:

1. **Static registry, by instance search** (no new trust, no cost at run time). `@[kernel_extern]` on `X` also
   declares `instance : HasCode X Float64 := ⟨X.host64⟩`; a launch `Host.launch k` takes `[HasCode k R]`, with a
   default instance "no code" that runs the semantics (later: the JIT). It finds code only where the kernel is a
   constant at the call site, which is where the library and `ofFnK` (if its tactic names the kernel and puts
   `@[kernel_extern]` on it) launch kernels. It cannot serve `Kernel.run k` with `k` a variable.
2. **Registry by the C text** (one new trusted statement, which is the existing one read differently). The trusted
   assumption of `Host.Compiled.store` is "the C compiled from `Kernel.toHostC k` computes `k`". So code compiled
   from a text serves every kernel with that text. A table from texts (or their hashes) to compiled functions,
   filled by `@[kernel_extern]` at initialisation, and **by the JIT on a miss** (compile the text, `dlopen`): the
   same table, the same trust. Cost: the text of a kernel must be computed once per kernel, so the API needs a
   `prepare k` step whose result a caller keeps (a closed term for a constant kernel).
3. Pointer equality on kernels: rejected (not a function of the logical value).

**Built later (branch `lane/host-jit`, 2026-12): way 2**, on top of way 1: the table by the C text, the JIT on a
miss, a disk cache, and generic code at `Float32`/`Float64` reaching compiled code (`ai/notes/host_jit.md`). The
known gap below is closed for `Tensor.ofFnK`, `ElemKernel.run` and the maps above their floor.

**Decided (user, 2026-11-22): way 1; way 2 is not to be done.** The compilation tactic (`compile_ofFn`,
`Kernel/OfFn/Compile.lean`, which already declares the kernel with `addAndCompile`) can also
run `addKernelExtern` on that constant and declare its `HasCode` instance. **No sharing between call sites**
(user): two call sites that make equal kernels make two constants and compile twice; that duplication is fine.

**Known gap, documented and left (user):** code that is generic in the scalar `R` gets no compiled code. At a
generic `R` instance search finds no `HasCode k R`, the launch runs the semantics, and the specialiser of Lean
does not search instances again at `Float32`/`Float64`. Compiled code is found only where the scalar is concrete
at the call site (the "generic dispatch" question of the branch `kernel-compile`).
The class would then be `KernelOps` with a `prepare`/`Prepared k` step, so that a backend can keep compiled code
and a tuned schedule per kernel.

## Stage 2: built (branch `maps`, 2026-11-22)

* **The registry** (`Kernel/Host/Registry.lean`): `Host.HasCode k R` (`Option (Host.Code k R)`) and
  `Host.HasFamilyCode fam R` (`Host.Family fam R`), each with a default instance of low priority that has no code.
  `@[kernel_extern]` on `X` declares `X.hasCode32`, `X.hasCode64` (`HasCode K R := ⟨some X.host<p>⟩`, `K` being
  `X` or `X.toKernel`), on a family `X.hasFamilyCode32`, `…64`. `Host.launch k`, `Host.launchInPlace k` take
  `[HasCode k R]` and run the semantics without code (`Host.Lemmas.launch_eq`: the reference, whatever the
  registry holds). `compile_ofFn` gets its entry through `@[kernel_extern]` (it keeps its direct launch on the
  operands, which is faster than any lookup).
* **The map path.** `Tensor.map f x` and `Tensor.zipWith` take, after `hk := by compile_map`, the code
  `c : MapCode₁ Ks k := by map_code` (`Interface/TensorKernel.lean`: a run of the map of the tree on the storage with
  the exact law `Vector.tensorMap f`, or none; default instance none). At `Float32`/`Float64` inside a declaration
  `d`, `map_code` (`Kernel/Host/MapCode.lean`) declares `d.map_<i> : Nat → Kernel := MapExpr.mapFam k`
  (reducible), compiles its member of one normalised axis with `@[kernel_extern]` (which registers
  `HasFamilyCode d.map_<i> R`), then `exact inferInstance`: the instances `instMapCode₁Float64`, … read
  `HasFamilyCode (MapExpr.mapFam k) R` and give `Host.mapRunFn₁`: the compiled member from the floor of the tuning
  key `map` (`zip`) on, NumLean's loop of `f` below it and for other numbers of axes. No user annotation. Exactly
  `Vector.tensorMap f` either way (`Host.Lemmas.toVector_mapRunFn₁`): the compiled entry is the same expression.
  No sharing between call sites (each compiles its own).
* **The class `TensorKernelOps` stays** as the backend's dispatch: on the host the generic loops at a generic
  scalar (the host's `KernelOps` is the interpreter, so removing the class would regress every generic caller), on
  the device the kernels of the language (`Ops.map`, `Ops.zip` through `KernelOps (CL K)`). The tree's code is an
  argument of `Tensor.map`, not of the class: the class keeps its signature and its laws.
* **Known gaps.** Code generic in `R` gets no code (as decided). A kernel compiled at a call site exists only in the
  C of that module: `#eval` in the same (interpreted) module of a map above the floor fails with "could not find
  native implementation" (as `Tensor.ofFnK`); below the floor it runs NumLean's loop.
* Measurements: `ai/notes/kernel_host_benchmarks.md`, "Element-wise maps".

## Next steps

* Move the host tuner into the library (it needs layouts with proofs: a small `Internal/` module).
* Done (branch `kp-complex-tuning`): the complex scalars read their cutoffs from the tables `c32`, `c64` of the same
  tuning file (`Table.ofCutoffs`, read by `Host.Choice.ofFloors`: the floor of every method; `gemmCols`, `gemvRows` are two more keys); the
  defaults are the measured cutoffs (`Host.Tuning.complexCutoffs32`, tested equal); `numleanTune` measures them.
* More variants per key on the host (tile sizes of `gemm`, lanes of the reductions) once the kernels exist in
  several schedules.

## Merged into `kernel-port` (2026-11-22, branch `kp-merge-backend`)

* `Host.tensorRingOpsAuto` is `kernel-port`'s `Host.leafSplit` of the dispatch by the table.
* New keys of the host table: `scatterAdd`, `copySlice` (class `fast`, the floor read by `Table.floor`;
  defaults `256`, `512`, the constants moved here from `Host/ScatterAdd.lean`, `Host/CopyAuto.lean`), read by the
  exact dispatches of `TensorScatterAddOps` (real and complex) and `TensorType.copySlice`; measured by the tuner
  (`moveOps`). The format version stays `1`: a file without these lines keeps the defaults.
* Merged with it: `kp-complex-tuning` (`106e361a`, the tables `c32`, `c64` of the complex cutoffs).
* The cutoffs of the real action on `Complex64` are in the table too (keys `realScal`, `realAxpy` of `c64`,
  `Host/RealAction.lean`).
* `kernel_port_plan.md` has the current state of `Kernel/`.
