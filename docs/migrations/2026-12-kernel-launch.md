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
