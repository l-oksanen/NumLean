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
| `(Prepared.ofKernelMemo k).test params ins gdims off m covered` | `Host.Jit.verdict k params ins gdims [m] proved` (`Host/Jit/Entry.lean`) | A test that asks whether a launch runs compiled code (SciLeanAMR `SciLeanAMRTests/PointUnion.lean`, `launchVerdict`) asks `verdict`: pure, no prepared kernel |
| `KernelOps.instSubsingleton`, `KernelOps.Lemmas.eq` | removed: two instances may differ in `hostScalar` and `loopBelow`. `KernelOps.Lemmas.launch_eq_launch` (`Run/LaunchLemmas.lean`): they have the same launches | A proof by `Subsingleton.elim` of two instances rewrites with `launch_eq_launch` |
| the host's `KernelOps` from `[TensorKernelOps Rs R]` | it asks for `[HasHostScalar Rs R]` | **No error when it is missing**: generic code that binds only `TensorKernelOps` gets the default instance, the interpreter. Bind `[HasHostScalar Rs R]` too, or a bundle that has it (`RealModelOps`) |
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

A launch that runs the interpreter for lack of compiled code stops the program above 65536 work items, as before; the
message now identifies the kernel.

## `Tensor.ofFnK` is a launch like every other

`compile_ofFn` made typed launches of its own at each call of `Tensor.ofFnK` (the precompiled code at a concrete float, two entries into
the JIT at a generic scalar). It now makes the kernel, its operands and the proof only, and `Tensor.ofFnK` is `KernelElem.run` of them
(`ElemKernel.run`; `ElemKernel.runArr` for small tensors). The values and their bits are the same.

| Before | After | What to do downstream |
|---|---|---|
| a `Tensor.ofFnK` at a concrete `Float32`/`Float64` was compiled with its module | compiled at the first launch by the JIT; without one (`NUMLEAN_JIT=off`, no C compiler) the interpreter, which stops above 65536 work items | `@[jit_precompile Float64]` (or `Float32`) on the declaration where a compiler at run time is unwelcome. A constant whose value is such a launch is computed, and its kernel compiled, when the program starts |
| `OfFnKernel` had the fields `result`, `result_eq` | removed; `Tensor.ofFnK f c` is `KernelElem.run c.kernel c.params c.ins J` by definition | NumLeanAD (`Site/Launch.lean`, `Literals.lean`, `FoldInt.lean`, `Unroll.lean`): `c.result_eq` becomes `rfl`; a constructor drops the two fields |
| `OfFnKernel R f` needed `[KernelOps R]` (23 arguments) | it has no launch: 22 arguments, without `[KernelOps R]`. `Tensor.ofFnK` takes `[KernelOps R]` as before, with the same arguments | NumLeanAD: `Site/Map.lean` (`OfFnKernel.ofEval`) drops the instance; `Site/Lift.lean`, which reads the arguments of `OfFnKernel.mk` by position, counts one less, and the two fields at the end are gone |
| `decl.ofFnK_<i>` only where the code was compiled, with `.launch64`, `.host64`, `.compiled64` | the constant of the kernel at every scalar, and nothing beside it | Name the kernel `decl.ofFnK_<i>` (`kernel_precompile`, tests). For a `Host.Code` of it put `@[kernel_extern]` on a kernel of your own |
| `decl.jitOfFn_<i>` | removed | NumLeanAD: look for `Tensor.ofFnK`, or the constant `decl.ofFnK_<i>` |
| `NumLean.Kernel.OfFn.Compile` imported the compiler of the host | it does not: in a module that imports only that, `KernelOps Float64` is the default one, the interpreter | `import NumLean`, or `NumLean.Kernel.Host.Jit.KernelOps` too. **No error without it** |
| `Tensor.ofFnK` at a float with instances of the operations that are not NumLean's: an error of `compile_ofFn` | the interpreter, with the value of those instances; where the body uses other operations than the instances (`x * x` of `Float`), the kernel of Lean refuses the proof | |
| `Host.Jit.withBody`, `slowLarge`, `trampText`, `Prepared.cellOf`, `bodyOf`, `HostScalar.select`, `Compile.ofLaunch`, `ofLaunchArr` | removed | |

A launch at one point costs up to about 115 ns more than the typed one did (`docs/design/kernel-launch.md`, decision 5).
