# Host JIT and platform together: the merge, and what downstream changes

Branch `lane/jit-platform`: `main` 8ce137ad, then `git merge --no-ff lane/platform-select` (994d5006), then
`git merge --no-ff lane/host-jit` (adb0eb68). Merge commits, no rebase. The design of each lane is in its own note:
`ai/notes/platform.md` (the platform of a scalar, `Platform.select`, `split_platform`) and `ai/notes/host_jit.md`
(the host JIT, the certificate, `@[jit_precompile]`). This note is about the two together.

## Conflicts and how they were resolved

* `NumLean/Scalar/Model.lean`: git merged the parent list of `RealModelOps` by itself (`HasPlatform R` first, then
  `ROps R`, the storage, `TensorRingOps Rs R`, `TensorKernelOps Rs R`, `Axpy R R`, and host-jit's fields `SmallRep`,
  `toSmallTensorOps`). The one conflict was the docstring of the class: both sentences kept (the element-wise
  operations of host-jit, the platform parent of platform-select).
* `Tests.lean`: merged by git (the imports of both lanes).
* Umbrellas: regenerated with `scripts/fix-imports.sh`. Two were out of date already on `lane/host-jit`
  (`NumLean/Kernel/Host/Jit.lean` lacked `Jit/Annotation` and `Jit/Map`; `NumLean/Storage.lean` lacked
  `Storage/HostScalar`); `NumLean/Scalar.lean` (with `Scalar/Platform`) came from platform-select unchanged.
* `AGENTS.md`: regenerated with `scripts/lint-layout.sh --agents`.

## The two designs against each other

### (a) Instance search

STEP2A

### (b) The host certificate and the platform are independent data

STEP2B

### (c) A launch inside a branch of `Platform.select`

STEP2C

## What each downstream changes

Common to all: move the pin of NumLean to the final commit of `lane/jit-platform` (stated in
`.agentcall/briefs/report-jit-platform.md`, first line) and copy its build output (`.lake/build` of the worktree
`.agentcall/lane-jit-platform`, built from exactly that commit). `RealModelOps R Rs` now has the parents
`HasPlatform R` (first) and `TensorKernelOps Rs R`, and the fields `SmallRep` and `toSmallTensorOps`; the class is in
`Type 1`. A *binder* `[RealModelOps R Rs]` in the parameters of a `structure` or `inductive` does not change its
universe; only a structure that stores an instance of the class as a field moves to `Type 1`.

The environment of every package that runs NumLean code at a host float: `NUMLEAN_JIT=on|off|warn` (default `on`),
`NUMLEAN_CC` (the C compiler; default the `clang` of the Lean toolchain, else `cc`), `NUMLEAN_JIT_TARGET=default`
(no wide build), `XDG_CACHE_HOME` (the cache, `numlean/jit` under it). The JIT's C (`c/numlean_jit.c`) comes with
NumLean's `moreLinkObjs` into every executable that imports NumLean: no link flag to add. It needs `dlopen` (glibc
2.34 or later). A program that runs a generic `Tensor.ofFnK`, `ElemKernel.run`, or a `Tensor.map`/`zipWith` above
the floor of the tuning keys `map`/`zip` (4096) at `Float32`/`Float64` compiles a kernel at its first launch (290 to
560 ms; 6 to 28 ms from the disk cache): benchmarks warm up first, or the generic declaration carries
`@[jit_precompile Float32, Float64]` (only the `Tensor.ofFnK` sites of its body are precompiled; see (c)).

### NumLeanAD (`~/Documents/NumLeanAD`, `main` at 6f83f85)

The dry run on `lane/host-jit` 8ec0fd5c (NumLeanAD commit 059d2e3, `.agentcall/briefs/report-jit-platform.md`
there) is the change to redo on this pin; nothing in platform-select adds to it.

* **Delete** the binders `[TensorKernelOps Rs R]` and `[LawfulTensorKernelOps Rs R]` next to `[RealModelOps R Rs]` /
  `[LawfulRealModelOps R]`: 64 in 22 files (`Benchmarks/NumLeanADGradBench/{Ba,Common,Det,Gmm,Hello,Ht,KMeans,Llsq,
  Lse,Lstm,Ode,Particle,Saddle}.lean`, including the `Params` structures of Gmm and Lstm and the pinned term of
  Gmm; `NumLeanADKernel/Fwd/CommandExample.lean`; `NumLeanAD/Meta/Notation/Deriv.lean`;
  `Tests/NumLeanADNumLeanTests/{AutodiffTest,LogSumExpRuleTest,LogSumExpTest,TapeGmm,TapeKMeans,TapeLstm,
  VecFwdTest}.lean`). The dry run did this as `git revert` of 6f83f85 except the pin files.
* **Revert** the TEMPORARY parts of 6f83f85: the case analysis of `@[autodiff]` (`Meta/Autodiff.lean`: the lawful
  kernel tier is bound always, as before), `kernelStorage?` and the `assuming lawful` elaborator
  (`Meta/Notation/Deriv.lean`: the macro is back), the `#guard_msgs` pins of binder lists (back to their earlier
  lists), the `## Temporary` section of `AGENTS.md`. This is the evidence the gate asks for: the dry run counted the
  lines with `TensorKernelOps` in `*.lean` going 76 → 12, the 12 being the `@[autodiff]` lawful binder in its old
  form with its pins, and `Rules/NumLean/LogSumExp.lean`'s tier-level binders without `RealModelOps` (older than
  6f83f85; they stay).
* **May delete** (not required, a second route otherwise): `{Rt} [SmallTensorOps R Rt] [KernelOps R]` in
  `NumLeanADKernel/Fwd/CommandExample.lean` and `{Rs'} [SmallTensorOps R Rs']` in
  `Benchmarks/NumLeanADGradBench/Ba.lean` beside `[RealModelOps R Rs]`: the model now carries
  `RealModelOps.SmallRep`/`toSmallTensorOps`, and `KernelOps R` comes from `Host.Jit.instKernelOpsHost`. Kept, a
  lemma stated with the binder's family `Rt` does not apply to code elaborated with the model's `SmallRep`.
* **Add** (platform): `fun_trans`/`data_synth` rules for `Platform.select` that take both branches, e.g.
  `fderiv 𝕜 (fun x => Platform.select R (f x) (g x)) = Platform.select R (fderiv 𝕜 f) (fderiv 𝕜 g)` under
  `Differentiable 𝕜 f`, `Differentiable 𝕜 g` (proof: `Platform.Lemmas.select_fun`, `select_cases`); only needed once
  NumLeanAD differentiates code that selects. No `HasPlatform` instance to add (all its scalars are NumLean's).
* Attributes: none needed (NumLeanAD has no `Tensor.ofFnK` site). Lakefile: the pin only.
* No regression expected at run time: no GradBench row reaches the JIT (maps below the 4096 floor; outputs identical
  with `NUMLEAN_JIT=off`). The cost of a call through the model's dictionary at tiny sizes: § Benchmark below.

### NumLeanOpenCL (`~/scilean/NumLeanOpenCL`, `main` at c288f58, pins NumLean de9a522b)

* **Add** `instance : HasPlatform CLFloat32 := ⟨.gpu⟩` and `instance : HasPlatform CLFloat64 := ⟨.gpu⟩`
  (`CL K` is `abbrev CL K := KCL`, so these are found through `CL Float32`, `CL Float64`). None at
  `CLComplex32`/`CLComplex64`: complex code selects by its real scalar.
* No binder to delete: it has no `[RealModelOps R Rs] [TensorKernelOps Rs R]` pair.
  `NumLeanOpenCL/Spec/MaxFloat32.lean:286` takes `[TensorKernelOps Rs R] [LawfulTensorKernelOps Rs R]` with tier
  binders, not the model: it stays. The `{Rt} [SmallTensorOps R Rt]` and `[KernelOps R]` binders of
  `NumLeanOpenCL/Kernel/{Buffers,Copy,Scatter,Plan}.lean` and of `Tests/OpenCLTests/Kernel*.lean` are tier binders
  (with `[ROps R]`, not `RealModelOps`): they stay.
* `TensorKernelOps` has a new field `hostScalar : Option (HostScalar K Ks) := none`: its
  `tensorKernelOps32`/`tensorKernelOps64` (`NumLeanOpenCL/HandWritten/Map.lean`) compile unchanged and must keep the
  default `none` (a device scalar has no host certificate).
* It has no `RealModelOps (CL K)` instance. A future one fills, besides its fields today: the `HasPlatform` parent
  (from the instance above, by instance search), `toTensorKernelOps` (`tensorKernelOps32/64`), `SmallRep`,
  `toSmallTensorOps` (the small tensors of `CL K`), and the lawful `LawfulTensorKernelOps (CLBuffer K) (CL K)`.
* `KernelOps (CL K)` (default priority) wins over `Host.Jit.instKernelOpsHost` (priority 100): no change. A test
  that `#synth KernelOps` at a host float now sees `Host.Jit.instKernelOpsHost`.
* Lakefile: the pin only (`-mfma -ffp-contract=off` are there already).

### NumLeanPerf (`~/scilean/NumLeanPerf`, branch `opencl-blas` at 9f91b8a; pins NumLeanOpenCL `kernel-port` and NumLean 247b9bed)

* The pin of NumLean, and of NumLeanOpenCL once its branch for this node exists (it is a dependency, so both move
  together).
* No binder to delete: `NumLeanPerf/Blas/NumLean.lean` takes tier binders `[ROps R] {Rt} [SmallTensorOps R Rt]`
  (with `Env`), not the model.
* No attribute to add (no `Tensor.ofFnK` site). A row that runs generic code at a host float now compiles at its
  first launch: the benchmark loop must warm up (it does: `<samples> <min-ms>`), and compare with
  `NUMLEAN_JIT=off` once to see the JIT's share.
* Lakefile: the pin only. `depLinkArgs` names NumLeanOpenCL's native library; the JIT's object comes with NumLean's
  `moreLinkObjs`.

### SciLean (`~/scilean/SciLean`, `main` at e6c2fb0, pins NumLean 8ce137ad)

* **Delete** `[TensorKernelOps Rs R]` in `SciLeanExamples/Schrodinger.lean:68` and
  `SciLeanExamples/Schrodinger/Internal/Impl/GroundState.lean:25` (beside `[RealModelOps R Rs]`; the same TEMPORARY
  pattern as NumLeanAD).
* No `RealModelOps` instance of its own (`SciLeanTests/Generalization/Probe.lean:593` only checks NumLean's at ℝ):
  nothing to add. No `Tensor.ofFnK` site: no attribute.
* Lakefile (`lakefile.toml`): the pin only.

### SciLeanAMR (`~/scilean/SciLeanAMR`, branch `kernel-port` at 7ed4166, pins NumLean a07dbac4)

* No `[RealModelOps R Rs] [TensorKernelOps Rs R]` pair. Its `{Rt} [SmallTensorOps R Rt]` binders (43 files under
  `SciLeanAMR/{LevelSet,Resample,Adapt,Points,Kernel,Interpolate}/`) are tier binders with `[ROps R]`, not beside the
  model: they stay. `[KernelOps R]` in `LevelSet/Internal/{Impl,Spec}/PointUnion.lean` (`ballUnionLaunch`) stays.
* `Tensor.ofFnK` sites: `SciLeanAMRExamples/FreeSurface/Internal/Kernels.lean` (17 sites) are at `Float`, not
  generic: the JIT is not involved, no attribute. If any becomes generic in the scalar, put
  `@[jit_precompile Float32, Float64]` on its declaration (and `(d := 2, 3)` where the kernel loops over the
  dimension `d`: several of them do, `Fin.foldl d`).
* Lakefile (`lakefile.toml`): the pin. Its `moreLinkArgs` name `-lNumLeanNative`, a library NumLean has not built
  since 8c116e30 (2026-11-22); it links today only because a stale `libNumLeanNative.so` is left in
  `.lake/packages/NumLean/.lake/build/lib`. Delete those three flags in each `[[lean_exe]]` (NumLean's C, with the
  JIT, comes through `moreLinkObjs`); a fresh checkout fails to link otherwise. Pre-existing, not from this merge.

### SciLeanFEM (`~/scilean/SciLeanFEM`, `master` at 1880e1a, pins NumLean a07dbac4 and SciLean 9c0962b4)

* No binder to delete; no `RealModelOps` instance of its own; its structures take `[RealModelOps R Rs]` as a
  parameter (`Quadrature/Types.lean`, `Space/Types.lean`), which stays in `Type`.
* No `Tensor.ofFnK` site (`Assembly/Internal/Impl/Kernel.lean:82` notes the gap).
* Lakefile (`lakefile.toml`): the pins of NumLean and SciLean (moved together). The `-lNumLeanNative` flags of its
  `[[lean_exe]]`s: as SciLeanAMR.

## Benchmark

STEPBENCH

## Defects found, not fixed (they do not block the merge)

STEPDEFECTS
