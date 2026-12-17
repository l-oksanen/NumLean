# The kernel launch of December 2026 (for downstream packages)

The launch of the host passes the Lean objects of a launch to an entry that is compiled with the kernel
(`docs/design/kernel-launch.md`). What changes for a package that uses the kernel language (NumLeanOpenCL, SciLeanAMR):

| Before | After | What to do downstream |
|---|---|---|
| `TensorKernelOps.hostScalar` | the class `HasHostScalar K Ks`, field `hostScalar`, a parent of `RealModelOps` | An instance of `TensorKernelOps` drops the field. A device scalar has no host scalar: the default `none` |
| `Host.Jit.memoForImpl` | `memoForImpl` (`Run/Memo.lean`), `unsafe` as before; `make : α → β` takes the key (it was `Unit → β`) | `fun _ => v` stays as it is; better use the argument in place of a captured key, so that a call allocates no closure. A kernel with static arguments: `Kernel.memo fam a` in place of a memo of one's own |
| `Host.Jit.Prepared.launch`, `launchOr`, `runAt`, `runInPlace` | `Host.Jit.launchWith`, `launchNewWith`, or a launch of `KernelOps` | Launch through `KernelOps`; a prepared kernel is not launched by hand |
| a launch with a precondition ran the interpreter of the host | `KernelOps.launchPre`, `launchNewPre` of the host run compiled code | Delete the workaround |
| `Host.Jit.slotPlan`, `fillSlots`, `fillLeaves`, `inputs`, `testText` (`Jit/Test.lean`) | removed: the entry does it | |
| `(Prepared.ofKernelMemo k).test params ins gdims off m covered` | `Host.verdict k params ins gdims [m] proved` (`Host/Test.lean`) | A test that asks whether a launch runs compiled code (SciLeanAMR `SciLeanAMRTests/PointUnion.lean`, `launchVerdict`) asks `Host.verdict`: pure, no prepared kernel. It assumes that the kernel has compiled code, so the test also asks `k.codegenIssues.isEmpty` (or `KernelOps.compiled k`, the answer for the running process) |
| `KernelOps.instSubsingleton`, `KernelOps.Lemmas.eq` | removed: two instances may differ in `hostScalar` and `loopBelow`. `KernelOps.Lemmas.launch_eq_launch` (`Run/LaunchLemmas.lean`): they have the same launches | A proof by `Subsingleton.elim` of two instances rewrites with `launch_eq_launch` |
| the host's `KernelOps` from `[TensorKernelOps Rs R]` | it asks for `[HasHostScalar R Rs]` (the scalar first) | **No error when it is missing**: generic code that binds only `TensorKernelOps` gets the default instance, the interpreter. Bind `[HasHostScalar R Rs]` too, or a bundle that has it (`RealModelOps`) |
| `Host.Jit.theTargets ()`, `Host.Jit.theTarget ()`, `Host.Jit.cpuSupports t` (values) | `Host.Jit.cpuTargets`, `Host.Jit.theTarget`, `Host.Jit.cpuSupports t` in `BaseIO` | `← Host.Jit.theTarget`. They answer with the machine and the environment, which no value of the logic may |
| `Host.Jit.dirPrivate` of a relative path or through a symbolic link | `false` | Give it the name of `IO.FS.realPath` |
| the compiler of the JIT saw the environment of the process | it sees `PATH`, `LD_LIBRARY_PATH`, `HOME`, `TMPDIR` | Name a script in `NUMLEAN_CC` for flags or other variables |
| `Float.cos`, `Float.exp`, `x ^ y` of floats at constants, computed by clang | calls of the C library | Nothing. Expected bits of a constant may change in the last place: they are now those of the function at run time |

## `@[jit_precompile]` on every launch

`@[jit_precompile Float32, Float64]` compiled the `Tensor.ofFnK` sites of a declaration; it now compiles every kernel that the
declaration launches, without changing the declaration. Annotations with scalars only, `@[nospecialize, jit_precompile Float64]`,
stay as they are. `@[nospecialize]` is no longer needed there: a generic `Tensor.ofFnK` with an argument of the scalar type compiles
where it is called at `Float32` or `Float64`. What differs:

| Before | After | What to do downstream |
|---|---|---|
| a `Tensor.ofFnK` of small tensors was skipped | compiled | Delete the workaround (Lanyon, the face launches of `Euler`, `Euler2D`) |
| `(d := 2, 3)` made a kernel per value with the literal in place of `d` | lists the values of a parameter on which the **kernel** depends, of any type | At a `Tensor.ofFnK` whose `d` is a parameter of the launch: drop the list (a warning says so) |
| a kernel that could not be compiled was left to the JIT silently | an error that names what the kernel depends on | List its values, or `(B := _)` for "by the JIT at run time" |
| an error on a declaration that exists already | `attribute [jit_precompile …] f` | |
| the attribute was read before the body | it is applied after the code of the declaration is compiled, and evaluates the kernels | A `module` imports the modules of its kernels with `public meta import` too |
| the linter `linter.numlean.jitSites` looked at `Tensor.ofFnK` | at every definition that launches kernels itself | `@[jit_unfold]` on a helper (it needs `@[expose]`), `@[jit_precompile …]` on the others |
| one build, for the default target | also one for `avx2,fma`: about twice the time of the C compiler | `(target "default")` for one build |
| a called declaration that launches was not looked at | a warning when its kernels are not compiled at the scalar | the attribute there, or `set_option linter.numlean.jitSites false in` |
| `Host.Jit.annotation`, `scalarTags`, `dimValues`, `lint`, `addImplementedBy`, `castTo` (`Jit/Annotation.lean`) | removed | |

New: `kernel_precompile k at Float64` (a kernel compiled with the module that names it, found with `NUMLEAN_JIT=off` too).

A process has one code for each text of a kernel (and target). When two libraries compile the same kernel with their modules, the
one that registers first decides which code runs, with the C flags of its package (`moreLeancArgs`); the other is not used.
Build them with the same flags (those of `docs/README.md`).

A kernel for which `Kernel.codegenIssues` is not empty has no compiled code on the host: its launches run the interpreter, and one of
more than 65536 work items stops the program. The issues to look for are a primitive of your own (it never had compiled code) and
**a step that loads from a shared array it stores to**. Before, the JIT compiled such a step as if each store took effect at
once, with wrong results where a work item loads what another one, or itself, has stored in the same step. Still compiled is a step in which
every work item loads and stores its own entry `[lid]` of that array only, loads first: `s[lid] := s[lid] + 1.0`. The check is on the syntax,
so it also refuses a few steps that were compiled correctly: one whose index is another expression with the value of `lid`
(`s[tx] := s[tx] + 1.0` in a group with the one axis `tx`; `let i := lid`, then `s[i] := s[i] + 1.0`), where it is enough to write
`[lid]`, and one that loads the entries of a stored array where no work item stores. Otherwise rewrite the step in two, with the
loads into a private variable:

```lean
  let mut v : real := 0
  v := s[(lid + 1) % 4]
  syncgroup
  s[lid] := v
```

A launch that runs the interpreter for lack of compiled code stops the program above 65536 work items, as before; the
message now identifies the kernel.

## `Tensor.ofFnK` is a launch like every other

`compile_ofFn` made typed launches of its own at each call of `Tensor.ofFnK` (the precompiled code at a concrete float, two entries into
the JIT at a generic scalar). It now makes the kernel, its operands and the proof only, and `Tensor.ofFnK` is `KernelElem.run` of them
(`ElemKernel.run`; `ElemKernel.runArr` for small tensors). The values and their bits are the same.

| Before | After | What to do downstream |
|---|---|---|
| a `Tensor.ofFnK` at a concrete `Float32`/`Float64` was compiled with its module | compiled at the first launch by the JIT; without one (`NUMLEAN_JIT=off`, no C compiler) the interpreter, which stops above 65536 work items | `@[jit_precompile Float64]` (or `Float32`) on the declaration where a compiler at run time is unwelcome. A constant whose value is such a launch is computed, and its kernel compiled, when the program starts. To find the sites: ``leanOptions := #[⟨`weak.linter.numlean.jitSites, true⟩]`` on the `lean_lib` in the `lakefile.lean` (off by default) |
| `OfFnKernel` had the fields `result`, `result_eq` | removed; `Tensor.ofFnK f c` is `KernelElem.run c.kernel c.params c.ins J` by definition | NumLeanAD (`Site/Launch.lean`, `Literals.lean`, `FoldInt.lean`, `Unroll.lean`): `c.result_eq` becomes `rfl`; a constructor drops the two fields |
| `OfFnKernel R f` needed `[KernelOps R]` (23 arguments) | it has no launch: 22 arguments, without `[KernelOps R]`. `Tensor.ofFnK` takes `[KernelOps R]` as before, with the same arguments | NumLeanAD: `Site/Map.lean` (`OfFnKernel.ofEval`) drops the instance; `Site/Lift.lean`, which reads the arguments of `OfFnKernel.mk` by position, counts one less, and the two fields at the end are gone |
| `decl.ofFnK_<i>` only where the code was compiled, with `.launch64`, `.host64`, `.compiled64` | the constant of the kernel at every scalar, and nothing beside it | Name the kernel `decl.ofFnK_<i>` (`kernel_precompile`, tests). `Host.Code` is gone too (the last section) |
| `decl.jitOfFn_<i>` | removed | NumLeanAD: look for `Tensor.ofFnK`, or the constant `decl.ofFnK_<i>`; the expected output of `NumLeanADKernel/Site/Example.lean` names `jitOfFn_<i>` |
| `Tensor.ofFnK` at a float with instances of the operations that are not NumLean's: an error of `compile_ofFn` | the interpreter, with the value of those instances; where the body uses other operations than the instances (`x * x` of `Float`), the kernel of Lean refuses the proof | |
| `Host.Jit.withBody`, `slowLarge`, `trampText`, `Prepared.cellOf`, `bodyOf`, `HostScalar.select`, `Compile.ofLaunch`, `ofLaunchArr` | removed | |

A launch at one point costs up to about 115 ns more than the typed one did (`docs/design/kernel-launch.md`, decision 5).

## The element-wise maps are launches; `MapExpr` and `TensorKernelOps` are gone

`Tensor.map`, `zipWith`, `mapSum` and `mapMax` were methods of `TensorKernelOps`, which took the tree of the function
(`MapExpr`). They are now a Lean loop below `KernelOps.loopBelow` entries and one launch from there on, of a kernel that
`compile_map` translates as `compile_ofFn` does, for real and complex scalars and small tensors alike (`Kernel/Map.lean`). The
values and their bits are the same, and so are the laws `Tensor.Lemmas.getElem_map`, `map_eq_ofFn`, `getElem_zipWith`,
`zipWith_eq_ofFn`, `mapSum_eq_foldl`, `mapSum_eq_foldl_fin`, `mapMax_eq_foldl`.

| Before | After | What to do downstream |
|---|---|---|
| `Tensor.cmap`, `czipWith`, `cmapSum`, `cmapMax` | `Tensor.map`, `zipWith`, `mapSum`, `mapMax` | Rename; likewise the lemmas `getElem_cmap`, `cmap_eq_ofFn`, `getElem_czipWith`, `czipWith_eq_ofFn`, `cmapSum_eq_foldl`, `cmapMax_eq_foldl` |
| `[TensorKernelOps Rs R]`, `[LawfulTensorKernelOps Rs R]`, `[ComplexTensorKernelOps Ks K]` as binders | `{Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [KernelOps R]`, or nothing next to `[RealModelOps R Rs]`, which gives both | Delete the binders next to a model (NumLeanAD: `Rules/NumLean/LogSumExp.lean` and the files that have them; NumLeanOpenCL `Spec/MaxFloat32.lean`). The maps of complex tensors need them for the real scalar `R`. Code generic in the complex scalar `K`, also under `[ComplexModelOps R K Ks]`, needs `[PairStorage R K Rs Ks] [ComplexPairMapArith R K]` in place of `[ComplexTensorKernelOps Ks K]`; at `Complex64` and `Complex32` nothing |
| instances of `TensorKernelOps` for a storage (NumLeanOpenCL `Data/Kernel/Map.lean`, `HandWritten/Map.lean`) | none: a backend gives `KernelOps R` | Delete them, with the printers of `MapExpr`. `KernelOps.loopBelow` and `KernelOps.compiled` keep their defaults (always the launch) |
| `x.mapSum f`, `x.mapMax f` on a device: lanes and segments (`Ops.mapSumByLanes`, `mapMaxSeg`, `mapMaxSeg2`) | one work item in the order of the law, the same result as on the host | A long sum on a device: `(x.map f).sum`, the reduction of `TensorRingOps` by lanes |
| `MapExpr`, `ComplexMapExpr`, `RealMapExpr`, `IsMap₁`, `IsMap₂`, `MapExpr.elemKernel`, `mapN`, … | the kernel `(c x).toOfFn.kernel`, an `ElemKernel`, of the argument `c`, which is a function of the tensor: `c : ∀ x, MapKernel R (fun i => f x[i]) x` for `map`, `c : ∀ x y, MapKernel R (fun i => f x[i] y[i]) x` for `zipWith` (there `(c x y).toOfFn.kernel`), `c : ∀ x, ReduceKernel R …` for the reductions, with `x y : Tensor X (Fin nI)` | NumLeanAD `NumLeanADKernel/Site/Map.lean`, `Site/Example.lean`: read the `OfFnKernel` as at a `Tensor.ofFnK`; SciLeanAMR `Spec/CSG.lean` (`getAt_zipWith`): quantify over the one argument `c : ∀ x y, MapKernel R (fun i => f x[i] y[i]) x` |
| `x.map f k params hf c`, `(nparam := n)`, `(c := MapCode₁.none _)` | `x.map f c`, the one argument that `compile_map` fills | Drop them. The loop alone is `Tensor.updateLoop` (`Tensor/Internal/EntryLoop.lean`) |
| `map_code`, `MapCode₁`, `MapCode₂`, `CMapCode₁`, `CMapCode₂`, `d.map_<i>`: the kernel of a map at a concrete float was compiled with its module | `d.ofFnK_<i>`, the kernel, at every scalar; compiled at the first launch by the JIT; without one the Lean loop | `@[jit_precompile Float64]` on the declaration where a compiler at run time is unwelcome |
| `TensorKernelOps.tensorMap … xmap …`, `Ops.map`, `Ops.zip`, `Ops.mapMax`, `Ops.gatherMap`, … through a layout | removed, nothing used them | A `Tensor.ofFnK` that reads through the layout, or `TensorType.copySlice` and a map |
| `import NumLean.Interface.MapExpr` for `compile_map` | `import NumLean.Kernel.Map.Compile` | In a `module` also `public meta import NumLean.Kernel.Map.Compile` |
| `Tensor.maxEntry`, `minEntry`, `sumExpSub`, `logSumExp`, `softmax` in `Tensor/Operations.lean` | in `Kernel/Softmax.lean`, the laws in `Kernel/SoftmaxLemmas.lean`; same names | An import of `NumLean.Tensor.Operations` alone no longer has them |
| the tuning keys `map`, `zip`, `mapMax` | removed; a file that has them is read, the lines are skipped | |
| `Host.Jit.kernelServed`, `mapServed`, `zipServed` : `Bool` | `Host.Jit.kernelCompiled : Trunc HasCode`, read through `KernelOps.compiled` | The answer is a setting of the process: as a `Bool` it let `native_decide` prove `False` (NumLeanNativeFalse `Host/Maps`) |

A module that writes maps generically gets the warning of `linter.numlean.jitSites` at them, as at a `Tensor.ofFnK`.

## `@[kernel_extern]` and the second form of the operations are gone

The operations of the tensor algebra exist once, in `NumLean/Kernel/Ops/`, and the host launches them as it launches a kernel of yours. With the second
form went the attribute that served it, its certificate and the registry. Values are the same; the bits too, but for the choice between loop and
kernel with `NUMLEAN_THREADS=1` (the last row).

| Before | After | What to do downstream |
|---|---|---|
| `@[kernel_extern] def k : Kernel := …` (also on an `ElemKernel`, a family, `(parallel := true)`, `(wide := …)`) | removed | Drop the attribute and launch `k` through `KernelOps`. To compile it with the module: `@[jit_precompile Float32, Float64]` on the declaration that launches it, or `kernel_precompile k at Float32, Float64`. Every launch may use several threads; `(wide := "avx512f")` is the JIT's choice, or `(target "avx512f", "avx2,fma", "default")` for a kernel compiled with a module |
| `k.host64.run params ins gdims out h`, `runInPlace`, `runNew`, `ElemKernel.runHost` | `KernelOps.launch`, `launchNew` (`Kernel/Run/Launch.lean`), `ElemKernel.run` | An output that is the storage of an input is declared so in the list of the outputs (`OutDecl`) |
| `k.host64.runPre`, `runAtPre`, `runInPlacePre` | `KernelOps.launchPre`, `launchNewPre`, with the same `hp : k.CallsPre …`; the result is a subtype | `.val` |
| `runAtIn` (proofs of the bounds in the place of the tests) | removed, nothing takes its place | The launch runs with bounds tests where the analysis finds no bounds. Ask when a kernel needs it (gap 21 of SciLeanAMR) |
| `k.launch64 …`, `launchIn64`, `callVIn64`, `Host.Direct` (operands, no tuples) | `KernelOps.launchOperands` (`Kernel/Run/Operands.lean`), for a kernel of one axis | One C function for every kernel; nothing is generated per kernel |
| `X.callsPre_of_loads` | removed | A lemma from `ElemKernel.Lemmas.callsPre_toKernel` (the example `g2pA_callsPre`, `Benchmarks/Kernel/Host/CellIndexBenchmark.lean`) |
| `HasCode X R` filled by an attribute, `HasFamilyCode`, `Host.Compiled`, `Code`, `Family`, `Cert`, `#check_host_certificates` | removed | |
| `Host.Ops.*`, `Host.Lib.*`, `Host.codes64`, `cxCodes64` | `Ops.*` (`Kernel/Ops/`, `Kernel/Complex/Ops.lean`), without the argument of the codes | At a float the instance of `KernelOps` is the host's |
| `Host.Ops.gemmNew`, `tiledAuto` | `Ops.gemmNewByTiles t m`, `Ops.gemmByTiles t m`; `Host.gemmNew`, `Host.gemm` for this tuning and machine | |
| `Host.Par.cap ()`, `Host.Par.l3Bytes ()` (values) | `Host.Par.threads`, `Host.Par.l3Bytes` in `BaseIO`; `Host.Par.many`, `Host.machine` as a `Trunc` | `← Host.Par.threads`. They answered with the process and the machine, from which `native_decide` proved `False` |
| the `par` lines of `gemv` and `gemmPack` in a tuning file | read and not used | |
| the team of the `par` line of `gemm fast` (`2097152:cores`) | not used; its floor still chooses the packing regime | The tuner still measures and writes it. The threads of a product are those of every launch: by its work and `axpy fast`. To cap them: the team of `axpy fast` (it caps every launch) or `NUMLEAN_THREADS` |
| `Host.parWorth` read the threads of the process | it reads the size of the call | With `NUMLEAN_THREADS=1` an update of more than about 65536 entries through a layout that is not contiguous has the bits of several threads now |

## The model carries the backend

| Before | After | What to do downstream |
|---|---|---|
| code generic in `[RealModelOps R Rs]` found the host's `KernelOps` at every scalar: at a device scalar a Lean loop over the entries, without an error | `RealModelOps R Rs` has the field `toKernelOps : KernelOps R`, which such code finds. No default | A backend sets it to its own instance (NumLeanOpenCL `Data/Model.lean`: `toKernelOps := KernelLang.instKernelOpsCLFloat32`, `…64`); without it the instance does not compile. Generic code needs no binder `[KernelOps R]`; one beside `[RealModelOps R Rs]` is now redundant, and a second backend that need not be the model's: delete it |
| `import NumLean.Scalar.Model`; `NumLean.Scalar` had the models | `NumLean.Kernel.Model` (the classes, above the class `KernelOps`), `NumLean.Kernel.Host.Model` (the instances of `Float32`, `Float64`, `ℝ`, `ℂ`, …) | A backend imports the first, a program the second, or `NumLean`. NumLeanOpenCL `Data/Model.lean`: the first. SciLeanFEM `SciLeanFEM/Basic.lean`: delete the line, the file imports `NumLean` |
| `Tensor.ofReal`, `re`, `im` in `Tensor/Operations.lean` | in `Kernel/Model.lean`, the laws in `Kernel/ModelLemmas.lean`; same names | An import of `NumLean.Tensor` alone no longer has them, nor the tensors of `Float32`, `Float64`, … : import `NumLean.Scalar.Float64.Storage`, … |

`scripts/check_trusted.py` of NumLean looks for `HostScalar.Seal` where it looked for `Host.Cert`.
