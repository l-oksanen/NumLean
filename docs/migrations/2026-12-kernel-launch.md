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

New: `kernel_precompile k at Float64` (a kernel compiled with the module that names it, found with `NUMLEAN_JIT=off` too).

A launch that runs the interpreter for lack of compiled code stops the program above 65536 work items, as before; the
message now identifies the kernel.
