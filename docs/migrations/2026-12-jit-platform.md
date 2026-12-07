# Host JIT and platform together: the merge, and what downstream changes

Branch `lane/jit-platform`: `main` 8ce137ad, then `git merge --no-ff lane/platform-select` (994d5006), then
`git merge --no-ff lane/host-jit` (adb0eb68). Merge commits, no rebase. The design of each lane is in its own note:
`docs/design/platform.md` (the platform of a scalar, `Platform.select`, `split_platform`) and `docs/design/host-jit.md`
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

Both parents are found from `[RealModelOps R Rs]` alone under the limits of the diamond tests of both lanes, and each
is the model's own projection at the transparency of instance unification:

* `Tests/Scalar/Platform.lean` (platform-select's limit, `synthInstance.maxHeartbeats 50`): `HasPlatform R`,
  `TensorKernelOps Rs R`, and both in one term; `(inferInstance : TensorKernelOps Rs R) =
  RealModelOps.toTensorKernelOps` by `with_reducible_and_instances rfl`.
* `Tests/Algebra/VectorSpaceDiamonds.lean` (host-jit's limit, 2000): `HasPlatform R` generic beside host-jit's
  `TensorKernelOps Rs R` and `SmallTensorOps R (RealModelOps.SmallRep R)`; at `Float64`/`Float32` the parent
  `RealModelOps.toHasPlatform` is the scalar's own instance (`instHasPlatformFloat64/32`).
* `Tests/Scalar/ComplexModelDiamonds.lean` (250, in the generic complex section): `HasPlatform R`, as on
  platform-select, unchanged.

The dictionary: every parent of `RealModelOps` is stored as a subobject (`HasPlatform`, `ROps`, `ArrayType`,
`TensorType`, `TensorRingOps`, `TensorKernelOps`, `Axpy`; `HasDefaultFlatRepr` has no data), then the fields
`SmallRep`, `toSmallTensorOps`. A parent projection is one field load whatever its position, so the new first parent
moves no field behind an extra indirection.

One redundant binder came out of the merge: platform-select's test `platformMapGeneric` took
`[RealModelOps R Rs] [TensorKernelOps Rs R]` (needed on `main`, where the model had no element-wise kernels); with
host-jit the second binder is a second route (the overlapping-instances linter warned). Removed.

### (b) The host certificate and the platform are independent data

**Not provable, and not added.** `hostScalar` is a field of `TensorKernelOps Rs R` and `platform` a field of
`HasPlatform R`; nothing relates them in an arbitrary instance. A certificate is a value of
`HostScalar.Seal R Rs p`, which is `Nonempty` for every `R`, `Rs`, `p` (`Storage/HostScalar.lean`: the type is
opaque without a constructor, but the instance `Nonempty (HostScalar.Seal R Rs p)` is how host-jit keeps it
inhabited for the logic), so a noncomputable model with `platform := .gpu` and `hostScalar := some ⟨p,
Classical.choice _⟩` is consistent: the implication fails in it. (Such a model cannot run: no running instance holds
a certificate that is not `hostCert32`/`hostCert64`, `Tests/Kernel/Host/JitAttacks.lean`; but the logic does not know
that.) Making it provable needs a link: a law `hostScalar.isSome → platform R = .cpu` in `LawfulRealModelOps` (or in
`TensorKernelOps`), which the brief rules out ("do not make either depend on the other otherwise"); left as a
question in the report.

Not needed for the use case either: where the certificate is `some` in code that runs, the scalar is `Float32` or
`Float64`, where `platform` is `.cpu` by `rfl` (`Platform.Lemmas.platform_float64/32`, `select_float64/32`), so a
`cpu` branch of `Platform.select` is reached and proved about without the certificate. In generic code the
certificate is read only by `implemented_by`/`@[csimp]` code, never by a logical definition (host-jit's `#guard` in
`Tests/Kernel/Host/JitGeneric.lean`), so no proof can use it.

### (c) A launch inside a branch of `Platform.select`

`Tests/IR/PlatformIR.lean`, one case each (the IR of the specialisation at `Float64` of code generic in the model):

* `ofSelG` (`@[jit_precompile Float64]`, a `Tensor.ofFnK` in each branch of `Platform.select R`) at `Float64`
  (`ofSel64`): the code calls the precompiled body of the `cpu` site, `ofSelG.ofFnK_1.callV64` (the C compiled with
  the module); `ofSelG.ofFnK_2`, `ofSelG.jitOfFn_2` (the `gpu` site) and `NumLean.Platform.*` are absent. The
  specialised code still reads `hostScalar64` and cases on its precision (the `f32` arm is the JIT's typed site):
  the certificate is a constant, not folded by the compiler; one load and a branch per launch.
* `mapSelG` (a `Tensor.map` in each branch, generic in the model) at `Float64` (`mapSel64`): the instance's loop
  (`Buffer.mapUIdx.loop`) below the floor of the tuning key `map`, `Host.Jit.mapJit` above it; no platform test.
  **A `Tensor.map` is not a site of `@[jit_precompile]`**: only `Tensor.ofFnK` reads the annotation
  (`Kernel/OfFn/Internal/Host.lean`), so a generic map above the floor compiles its kernel at its first launch even
  under the attribute. The docstring of `Kernel/Host/Jit/Annotation.lean` says the attribute covers "`Tensor.ofFnK`,
  `Tensor.map`, `Tensor.zipWith`, …": that is wrong (host-jit's own note says `ofFnK` only). Listed below, not fixed.
* (`mapKnown`, platform-select's case: a map in a branch at a *known* scalar runs its `map_code` member as outside a
  selection; unchanged.)

## Without the JIT (round 2)

NumLeanOpenCL's validation found a regression against `main`: with `NUMLEAN_JIT=off` the host `Tensor.softmax` on
`Float32^[10^6]` stopped ("no compiled code … more than 65536 (semanticsSmall)"). On `lane/host-jit` the instances'
`tensorMap`/`tensorZip` above the floor launched the kernel of the tree through `kernelOpsAt`, whose launch without
a body is the interpreter. Fixed in `Kernel/Host/Jit/Map.lean`: the JIT launch is taken only when `Host.Jit.kernelServed`
(an `opaque` `Bool`, `implemented_by` the question to the prepared kernel of the launch) says that the JIT has its
body; otherwise the loop of `f`. The two branches are proved equal (`Lemmas.mapJit_eq`, `zipJit_eq`), so the
answer changes no value. One new trusted site (`kernelServed`: only that its compiled code is a total function into
`Bool`). `withBody` was tried first: it puts the construction of the prepared kernel (closures) on the caller's path,
which `Tests/IR/TensorKernelIR.lean` refuses. Per kind of launch:

| launch | with the JIT unavailable (this branch) | on `main` |
|---|---|---|
| `Tensor.map`, `Tensor.zipWith` through the instance of `Float32`/`Float64` (code generic in the scalar; NumLean's generic functions such as `Tensor.softmax`) | the loop of `f` at every size (`Host.Jit.mapB`/`zipB`: below the floor the loop; from it on the JIT launch when `kernelServed` says the JIT has its body, the loop otherwise) | the loop |
| `Tensor.map`, `Tensor.zipWith` at a concrete float (`map_code`) | its compiled member, as on `main` (the JIT is not involved) | the same |
| `Tensor.mapSum`, `Tensor.mapMax` | the loop; `mapMax` the compiled folds of the library (the JIT is not involved) | the same |
| `Tensor.ofFnK` at a concrete float | its precompiled member (the JIT is not involved) | the same |
| `Tensor.ofFnK` in generic code with `@[jit_precompile …]`, at an annotated scalar | its precompiled body | (no generic sites) |
| `Tensor.ofFnK` in generic code, not annotated (or the other precision) | the launch of the semantics: the interpreter up to `semanticsSmall` (65536) entries, a stop above unless `NUMLEAN_ALLOW_SEMANTICS=1` | the interpreter likewise (the default `KernelOps`) |
| `ElemKernel.run`, `Kernel.run`, `Ops.*` through `KernelOps R` at a host float | the interpreter (`instKernelOpsHost` falls back to `instKernelOpsDefault`) | the interpreter (`instKernelOpsDefault`) |
| the tensor algebra (`TensorRingOps`: the dispatch), copies, scatter-add | unchanged: the JIT is not involved | the same |

"Unavailable": `NUMLEAN_JIT=off`, no C compiler (`NUMLEAN_CC` missing, no `clang` in the toolchain, no `cc`), a
compilation that fails. A kernel whose resolution found no body is not resolved again in the process (the cell keeps
`noBody`), so a failing compiler runs once per kernel, not at every launch; `NUMLEAN_JIT=warn` prints one line per
kernel without code. Checked by the group `KernelLang.Host.JitOff` (the three ways; map, zip at both floats on
`10^6` and `50000` entries, `Tensor.softmax` on `Float32^[10^6]`, a concrete `ofFnK`: bits of the loop, time of the
loop's order, nothing compiled).

**A deployed program on a machine without a compiler** runs as on `main`: the loops and the precompiled kernels.
What it does not get is what the JIT adds (the compiled kernel of a generic map above the floor). The one place
where it meets the interpreter is the one `main` had too: a launch through `KernelOps` (an unannotated generic
`Tensor.ofFnK`, `ElemKernel.run`), which stops above 65536 entries. Such a program puts
`@[jit_precompile Float32, Float64]` on its generic `ofFnK` declarations.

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
* **Run CI once with `NUMLEAN_JIT=warn`** and check that it prints no `not private` line and no
  `compilation … failed` line. The JIT is silent by default, so a refused cache (every process compiles again) or a
  failing compiler (maps run the loop) is otherwise invisible.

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
* **Run CI once with `NUMLEAN_JIT=warn`** and check that it prints no `not private` line and no
  `compilation … failed` line. The JIT is silent by default, so a refused cache (every process compiles again) or a
  failing compiler (maps run the loop) is otherwise invisible.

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
* **Run CI once with `NUMLEAN_JIT=warn`** and check that it prints no `not private` line and no
  `compilation … failed` line. The JIT is silent by default, so a refused cache (every process compiles again) or a
  failing compiler (maps run the loop) is otherwise invisible.

### SciLean (`~/scilean/SciLean`, `main` at e6c2fb0, pins NumLean 8ce137ad)

* **Delete** `[TensorKernelOps Rs R]` in `SciLeanExamples/Schrodinger.lean:68` and
  `SciLeanExamples/Schrodinger/Internal/Impl/GroundState.lean:25` (beside `[RealModelOps R Rs]`; the same TEMPORARY
  pattern as NumLeanAD).
* No `RealModelOps` instance of its own (`SciLeanTests/Generalization/Probe.lean:593` only checks NumLean's at ℝ):
  nothing to add. No `Tensor.ofFnK` site: no attribute.
* Lakefile (`lakefile.toml`): the pin only.
* **Run CI once with `NUMLEAN_JIT=warn`** and check that it prints no `not private` line and no
  `compilation … failed` line. The JIT is silent by default, so a refused cache (every process compiles again) or a
  failing compiler (maps run the loop) is otherwise invisible.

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

`hostJitBench` (host-jit's table: update, map, zipWith, mapSum, ofFnK, run at `n = 1, 16, 1000, 10^6`, ofFnK
`Float32`, the first launches), and the new mode `hostJitBench model`. One thread, `taskset`. **Indicative only:**
load 10 to 31 on 20 cores (other lanes building). Bits equal in every row of every run.

**Merged against host-jit's own build.** host-jit's binary at its head (adb0eb68, built in its worktree) and the
merged binary were run on the same core one right after the other. The first pair (core 7) could not be compared: the
*concrete* column of the second run was 2 to 3× slower too, and the concrete code is the same in both builds. The
second pair (core 15, load 17 to 28) agrees within noise in every row. For example, host-jit first, merged second:

| row | n | concrete | generic |
|---|---|---|---|
| update | 1 | 38.7 / 37.9 ns | 37.6 / 37.3 ns |
| map | 1 | 36.6 / 37.9 ns | 40.9 / 32.0 ns |
| ofFnK | 1 | 290 / 245 ns | 252 / 306 ns |
| run | 1 | 214 / 308 ns | 2.55 / 3.22 µs |
| mapSum | 1000 | 3.80 / 4.36 µs | 3.79 / 4.34 µs |
| ofFnK | 10^6 | 6.21 / 7.60 ms | 6.76 / 6.67 ms |
| ofFnK `Float32` | 1000 | 1.42 / 1.38 µs | 1.38 / 1.37 µs |

The platform parent adds one subobject to the model's dictionary. A launch from specialised generic code reads no
field of it: `Platform.select` is gone at a known scalar (`Tests/IR/PlatformIR.lean`). Rows outside host-jit's
budget are outside it the same way in both builds: `run` (the `ElemKernel.run` fixed cost, host-jit's open item),
and single 1.1× misses at `n ≥ 1000` that change between runs.

**Calls through the model's dictionary, not specialised** (`hostJitBench model`, core 15, load 31). The generic
function is compiled once, `@[noinline, nospecialize]`, and called with the dictionary. `dot` goes through the whole
model (`[RealModelOps R Rs]`) or through only the classes it needs (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs]
[RingOps R] [Star R] [TensorRingOps Rs R]`). The update goes through the model:

| row | n | concrete | classes (dot) / specialised (update) | model |
|---|---|---|---|---|
| dot | 1 | 113 ns | 1.53 µs | 1.47 µs |
| dot | 16 | 148 ns | 11.22 µs | 11.27 µs |
| dot | 1000 | 1.64 µs | 3.20 µs | 3.12 µs |
| update | 1 | 61 ns | 62 ns | 1.88 µs |
| update | 16 | 107 ns | 106 ns | 11.40 µs |
| update | 1000 | 1.63 µs | 1.82 µs | 2.29 µs |

* **The model's dictionary costs nothing at a call.** Through the whole model and through the five classes `dot`
  needs, the time is the same. Each parent is a subobject, so a projection is one load.
* **A call that is not specialised is slow at small sizes, whatever the dictionary.** It takes about 1.5 µs at
  n = 1 and about 11 µs at n = 16 (about 0.7 µs an entry), against 0.1 µs concrete; above the dispatch's floor
  (n = 1000) it is within 2×. The same code specialised (`update`, column 4) costs what the concrete code costs. So
  the cost is in running the operation's code unspecialised, not in the model. Probably it is the generic loops of
  the dispatch below its floor (`tensorRingOpsAuto64` → `instTensorRingOpsOfArrayType` on `Buffer`) run through the
  dictionaries, but this was not profiled.
  This build cannot show whether `main` has the same cost: `main`'s hostJitBench has no such row, and no build of
  `main` was available to run one. It applies to NumLeanAD only where its code is not specialised: GradBench primals
  are specialised at `Float64`, and `det`'s 0.3 → 0.5 µs is not explained by this row. **Open, for a bench node:**
  this row on `main`'s build, and NumLeanAD's `det` smallest primal on `main` against this branch under the same load.

## Defects found, not fixed (they do not block the merge)

* `Kernel/Host/Jit/Annotation.lean`: the module docstring says `@[jit_precompile]` precompiles `Tensor.map` and
  `Tensor.zipWith` sites; it precompiles `Tensor.ofFnK` sites only ((c) above).
* Umbrellas `NumLean/Kernel/Host/Jit.lean` and `NumLean/Storage.lean` were out of date on `lane/host-jit`
  (regenerated here).
* Downstream, pre-existing: the `-lNumLeanNative` link flags of SciLeanAMR and SciLeanFEM.

## After the review: the certificate's type, what each downstream changes

The review (`review-jit-platform.md`, must-fix 1) showed safe code reusing `hostScalar64` in a model whose `mul`
adds. The fix changes public types:

* `HostScalar.Seal R Rs p` → `HostScalar.Seal R Rs p ops arr flat` (`ops : ROps R`, `arr : ArrayType Rs R`,
  `flat : HasDefaultFlatRepr R Rs`); `HostScalar R Rs` takes these three as instance binders; `hostCert64`,
  `hostCert32` are at NumLean's instances; `HostScalar.select` takes them.
* `Host.Cert`, `Host.Compiled`, `Host.Code`, `Host.Family`, `Host.HasCode`, `Host.HasFamilyCode` take `[ROps R]`
  (after `[ArrayType Rs R]`): a use with all arguments explicit (`@Host.Compiled …`) gains one.
* `Host.Jit.kernelServed`, `kernelOpsAt`, `Prepared.runAt`, `mapB`/`zipB` read the certificate at the instances of
  the context.
* Removed: `Prepared.key`, `Prepared.pre`, `Prepared.withKeys`, `siteMemo`, `memoFor` (now `ofKernelMemo`, logically
  `ofKernel`), `#check_jit_keys`. Made `unsafe`: `Cell.set`, `Jit.add`, `Jit.resolve`, `memoForImpl`. `Jit.find`
  takes the text beside the key.
* `@[kernel_extern]` refuses where the instances at `Float32`/`Float64` are not NumLean's; `compile_ofFn` and
  `map_code` then fall back (the kernel language, the loop).

`TensorKernelOps.hostScalar : Option (HostScalar K Ks) := none` is unchanged in source: the class already has the
binders `[ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]`, so the field's type now names them.

Checked by grep of each downstream (read-only, at the commits below) for every name above, `HostScalar`,
`hostScalar`, `hostCert`, `kernel_extern`, `map_code`, `compile_ofFn`, `TensorKernelOps`:

* **NumLeanAD** (`6f83f85`): **nothing to change** for this. It names none of the declarations; its two mentions of
  `compile_ofFn` are in a docstring. Its instances are NumLean's, so its kernels compile as before. The changes of
  `docs/design/host-jit.md` § "What downstream must change" (the TEMPORARY binders) are unaffected.
* **NumLeanOpenCL** (`c288f58`): **nothing to change.** `tensorKernelOps32`/`tensorKernelOps64`
  (`HandWritten/Map.lean:300,307`) and `instTensorKernelOpsCLFloat32/64` (`Data/Kernel/Map.lean`) leave
  `hostScalar` at its default `none`: the default elaborates at any instances (the type is
  `Option (HostScalar (CL Float32) (CLBuffer Float32))` at the `ROps (CL Float32)` etc. of the class, and `none`
  needs no certificate). `Tests/OpenCLTests/KernelMap.lean` `#synth`s these instances; the printed name does not
  change. A device scalar can never be given `some` of NumLean's certificates (other scalar, other instances), as
  before.
* **NumLeanPerf** (`9f91b8a`): **nothing to change**: it names none of these.
* **Every package**: a package that wrote `attribute [local instance] myROps` (or an `ArrayType`/`HasDefaultFlatRepr`
  of its own at `Buffer Float`) around a concrete `Tensor.ofFnK` or `Tensor.map` now gets the kernel language or
  the loop there, not compiled C, and `@[kernel_extern]` there is an error; no downstream does this (grep above).

## Found after the review: fixed after review 2

* **A generic `Tensor.ofFnK` without `@[jit_precompile]`, at a host float, with the JIT unavailable, stopped at every
  size** (present at `3ffcf630` and `9fd64a8f`): the slow path of the typed call site was the stop of the
  precompiled launches. Fixed after review 2: the site's launch without compiled code is `Host.Jit.slowLarge`, the
  interpreter under `runSemanticsLarge` (silent up to `semanticsSmall` work items, a stop above, as on `main`), with
  the reason of a JIT site. `JitOff` checks both (1000 and 70000 entries, three ways). No downstream change.

## After review 2: what changes for the downstreams

* Changed: `Host.Jit.loadChecked (so text)` (no `.c` path), `Host.Jit.compileInto` (returns the body),
  `Host.Jit.cacheDir : IO (Option FilePath)`; removed `Host.Jit.privateDir`; new `Host.Jit.resolveKeyed`,
  `Host.Jit.textSymbol`, `Host.Jit.ownerOnly`, `Host.Jit.slowLarge`. Grepped again in NumLeanAD (`6f83f85`),
  NumLeanOpenCL (`c288f58`), NumLeanPerf (`9f91b8a`): none names them. **Nothing to change** in any of them.
* At run time: a library of an older build's cache has no `numlean_jit_text`, so its first load is refused and the
  kernel is compiled again, once (the message "the cache of … is not the text of the kernel: compiled again" on
  standard error). The cache directory and `numlean` above it are set to `0700` when they are the user's. A
  generic `Tensor.ofFnK` without `@[jit_precompile]` at a host float without the JIT runs the interpreter up to
  `semanticsSmall` work items, as on `main` (it stopped at `9fd64a8f`): a downstream CI without a compiler that
  aborted there no longer does.

## After the downstream pass (2026-12-07): what changes for the downstreams

* **Small maps cost what they cost on `main` plus one comparison.** `Host.Jit.mapBImpl`/`zipBImpl` test
  `numel < floor` inline first; the decision of the JIT (`mapServed`, `zipServed`, renamed from `mapTakesJit`,
  `zipTakesJit`, which also took the floor) and the launch are in the other branch only, and so are the tree and the
  closures of the parameters; from the floor on without a body the loop runs out of line (`mapLoopFar`,
  `zipLoopFar`, specialized on `f`). Nothing to change downstream. NumLeanAD's small maps (the `lse gradient n4`
  row) are **expected** to get back the time of `main`: measured here only, against the loop in the same binary
  (`hostJitBench small`; the report, "After the downstream pass"), **not measured in NumLeanAD**. The row is to be
  measured in NumLeanAD's own report (stage 9); the manager has asked that lane for it.
* **The JIT prints nothing in the default mode.** Every message goes through `Host.Jit.note` and shows under
  `NUMLEAN_JIT=warn` only: a build-time `#eval` that launches a JIT kernel no longer adds messages to a
  `#guard_msgs` (the six NumLeanADKernel example modules). A downstream that wants the lines sets
  `NUMLEAN_JIT=warn`. Each downstream section above now says: run CI once with `NUMLEAN_JIT=warn` and check that it
  prints no `not private` and no `compilation … failed` line (review 4).
* **The cache has a format** (`Host.Jit.cacheFormat`, `2`, in `diskKey`): the entries written by earlier commits of
  this branch are never found again (each kernel is compiled once more, silently); they can be deleted
  (`rm -rf ~/.cache/numlean/jit`). Nothing reads the old entries.
* Grepped NumLeanAD, NumLeanOpenCL and NumLeanPerf for `mapTakesJit`, `zipTakesJit`, `diskKey`, `Jit.mode`,
  `NUMLEAN_JIT` and `NumLean JIT`: only the agents' briefs, reports and journals name them. **Nothing to change.**

## On main f08ef48e (the integration of 2026-12-07): what the downstreams change to move to it

`lane/jit-platform` now contains `main` f08ef48e (kernel-readability-2: Kernel renames and file moves, one `docs/`
folder, licence headers), by a merge commit; 667fe340, on which the downstream lanes are validated, is an ancestor.
**The JIT and the platform are unchanged** (no name, API, behaviour or trusted site of this branch changed in the
merge; the generated C of the typed JIT site and of the maps below the floor is identical to 667fe340's). What a
downstream changes is **main's renames**, which `docs/migrations/2026-12-kernel-renames.md` lists, with a `sed`
script (run it twice). Grepped read-only at the commits of their `lane/jit-platform` worktrees (`.lean` files, not
`.lake`):

* **NumLeanAD** (`8c846bc`). `NumLeanAD/` itself: **nothing** (its hits are its own names: `LawfulAxpy.axpy_eq`,
  Mathlib's `mul_eq_…`). `NumLeanADKernel/` uses the IR's short names and two moved modules:
  * `lsize` → `groupSize` (173 occurrences, `k.lsize` and its own variables of that name, which the `sed` renames
    too, harmlessly), `wctx` → `stepCtx` (82), `uctx` → `uniformCtx` (55), `ssize` → `sharedSizes` (34),
    `wsig` → `stepSig` (6), `laxes` → `groupAxes` (6), `usig` → `uniformSig` (2), in `Rev/`, `Fwd/` (the fields of
    `Kernel` in its pattern matches: `⟨sig, shared, ssize, laxes, body⟩`);
  * imports: `NumLean.Kernel.Run.Tensor` (`Basic.lean`) → `NumLean.Kernel.Run.Launch` and/or
    `NumLean.Kernel.Run.Independent`; `NumLean.Kernel.Scatter.AccessPatternLemmas` (`Rev/Pattern.lean`) →
    `NumLean.Kernel.Relation.AccessPatternLemmas`; `NumLean.Kernel.Scatter.RelationLemmas` (`Rev/PatternRev.lean`) →
    `NumLean.Kernel.Relation.RelLemmas`;
  * one docstring (`Fwd/Examples.lean:272`) names `Ops.gemmNew` as the launch of `gemmRegB`: on main that is
    `Ops.gemmNewByBlocks`; `Ops.gemmNew` is the plain product.
* **NumLeanOpenCL** (`a00cb86`): the migration guide was written for it; it uses most of its tables.
  * Identifiers (occurrences): `tensorRingOpsOfKernels` → `tensorRingOpsByLanes` (43), `axpyGrid` → `Layout.grid2`
    (43), `axpyInts` → `Layout.ints2` (19), `lsize` (21), `rgmap` → `gatherRealMap` (13), `scatterR` →
    `scatterSet` (10), `scatterAddR` → `scatterXpby` (8), `scatterAddRed` → `scatterAdd` (5), `laxes`, `wctx`,
    `ssize`, `gmap` → `gatherMap`, `copySliceR` → `copySlice`, `cupdK` → `cupd`, `cscalR` → `cscal`,
    `axpy_posX`/`axpy_posY`/`axpy_posY_inj`/`axpySelf_disj` → `Layout.Lemmas.posN_ints2_…`, `LazyCached`
    (now in `Run/Cached.lean`).
  * **Not a rename**: `Tests/OpenCLTests/KernelGemm.lean` calls the device driver `gemmNew … (tune := …)` and the
    reference `gemmNewRef`: on main the driver is `Ops.gemmNewByBlocks` and the reference is `Ops.gemmNew` (rename
    the driver first). `axpyRef`, `mulRef` lose `Ref` (`Ops.axpy`, `Ops.mul`).
  * Imports: `NumLean.Kernel.Tuning` → `NumLean.Kernel.TuningFiles`, `NumLean.Kernel.DeviceTune` →
    `NumLean.Kernel.Ops.DeviceTune`, `NumLean.Kernel.Run.Tensor` → `Run.Launch` / `Run.Independent`.
* **NumLeanPerf** (`e6c2967`): **nothing of its own** (it imports `NumLean.Kernel.Ring.TensorRingOps`, unchanged;
  its `gemm` hits are its own benchmark names). It moves with NumLeanOpenCL's pin.
* For every downstream, of this branch: **nothing new.** The notes moved: `ai/notes/host_jit.md` →
  `docs/design/host-jit.md`, `ai/notes/platform.md` → `docs/design/platform.md`, this note →
  `docs/migrations/2026-12-jit-platform.md` (a downstream document that cites them updates the path). The instances
  `TensorKernelOps` of `Float32`/`Float64` moved, with main, from `NumLean.Kernel.Host.Ops.MapMax` to
  `NumLean.Kernel.Host.MapAuto` (no downstream imports either; `import NumLean` has both).
