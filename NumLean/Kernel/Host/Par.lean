/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.System.IO
public import Mathlib.Data.Quot

/-!
# The threads of the host

A launch of compiled code (`Host/Jit/Launch.lean`) runs its groups on a **fork-join pool of threads** written in C,
`c/numlean_par.c` (`c/numlean_par.h`), which the library links (the target `numleanPar` of `lakefile.lean`, in the shared library of
NumLean and in every program that imports it). A launch gives the pool its number of groups, the body that runs a range of them, and
a **team word** (at most how many threads, `Host.Tuning.ParMax.word`); the pool runs every group exactly once and returns when all
have run. The groups of a launch are independent (`Kernel.Independent`, which a launch asks for), so the result is the same bits for
every team and every schedule: **the threads change the speed only**. What is trusted of the pool is stated at
`Host.Jit.launchWith`.

**`NUMLEAN_THREADS`**, read once per process by the C: unset, the number of performance cores this process may run
on (its affinity mask, within the CPU quota of its cgroup); `1`, no thread is ever created and every launch runs on
the thread that calls it; `N` (1 to 4096), at most `N` threads on one launch (and never more than the allowed
CPUs); anything else stops the program with a message. It is an **inert** variable: it changes how fast, never what
is computed.

**The machine** (`numlean_par_topo`): the allowed CPUs, physical cores (SMT siblings), performance and efficiency
cores (Intel hybrid, ARM capacities), L3 domains, NUMA nodes, cache sizes and the cgroup quota, read from sysfs once
per process, with fallbacks when sysfs cannot be read (`sysconf`, no SMT, one L3 domain). The workers are created in
the order performance cores first, grouped by L3 domain; they are not pinned. `Host.Par.describe` is the machine as
this process sees it, one line of `key=value` words; `Host.Par.describeMachine` the machine itself, the descriptor a
tuning file records (`Host/Tuning.lean`).

**Floating point.** A worker starts in the default floating-point environment (`fesetenv(FE_DFL_ENV)`): round to
nearest, no flush of subnormals, the environment the kernels assume of every thread that runs them
(`Dialect.hostGuards`). A program that changes the environment of its own threads is outside that assumption, as
before.

The functions here ask the C. They are `BaseIO` actions: their answers differ between processes, machines and settings of
`NUMLEAN_THREADS`, so none of them is a value of a safe function without arguments, from two of whose answers `native_decide` would
prove `False`. A pure function that depends on one takes it through a `Trunc`, with the proof that its result is the same for every
answer (`many`, `Host.machine`), or is `unsafe` code of a launch (`Host.Jit.Prepared.team`). `pinCaller` is for the tuner
(`Tools/Tune/Host.lean`) only. There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Par

/-- **The most threads that work on one launch** in this process: `NUMLEAN_THREADS` (at most the allowed CPUs), or
its default, the performance cores this process may run on (`numlean_par_threads`). Stops the program with a
message when `NUMLEAN_THREADS` is not a number from 1 to 4096. -/
@[extern "numlean_par_lean_threads"]
opaque threads : BaseIO UInt32

/-- **The worker threads that the pool has created so far** in this process: `0` until the first launch with a team
of more than one thread, and always `0` with `NUMLEAN_THREADS=1` (`numlean_par_workers`). -/
@[extern "numlean_par_lean_workers"]
opaque workers : BaseIO UInt32

/-- **The machine as the pool sees it**, one line of `key=value` words: `cpus` (allowed logical CPUs), `cores`,
`perf_cores`, `hybrid`, `smt`, `l3_domains`, `l3_cores` (cores of the largest L3 domain), `numa`, `quota` (the
cgroup's CPU limit, `0`: none), `l2` and `l3` (bytes), `team` (the default of `NUMLEAN_THREADS`), `sysfs` (`0`: the
fallbacks) (`numlean_par_describe`). -/
@[extern "numlean_par_lean_describe"]
opaque describe : BaseIO String

/-- **The machine itself**, in the words of `describe`: every online CPU, whatever the affinity mask and the cgroup
quota of this process (`numlean_par_lean_describe_machine`): the descriptor that a tuning file records, the same
for a tuner pinned to one core as for a program that runs on all. -/
@[extern "numlean_par_lean_describe_machine"]
opaque describeMachine : BaseIO String

/-- The run-time body of `many`. -/
unsafe def manyImpl (_ : Unit) : Trunc Bool := Trunc.mk (unsafeBaseIO (do return 1 < (← threads)))

/-- **Whether several threads may work on one launch in this process** (`threads`). **Trusted:** that the compiled code returns a
`Bool`, which is all that its type says: every process has its own answer, and all values of `Trunc Bool` are equal, so no statement
depends on it. A caller gives the proof that its result is the same for both. -/
@[implemented_by manyImpl]
opaque many (_ : Unit) : Trunc Bool

/-- **The L3 cache of a domain**, in bytes: that of the smallest L3 domain of the CPUs this process may run on
(`numlean_par_l3_min`; `0` when sysfs does not say). The matrix product on several threads packs `B` by its footprint against it
(`Host.machine`). -/
@[extern "numlean_par_lean_l3_bytes"]
opaque l3Bytes : BaseIO UInt64

/-- **Pins the calling thread to the logical CPU `cpu`** (`sched_setaffinity` of the thread); `true` on success. For
the tuner only (`Tools/Tune/Host.lean`: its serial measurements run in a process pinned to one core), not used by
the library: the pool never pins a thread. -/
@[extern "numlean_par_lean_pin_caller"]
opaque pinCaller (cpu : UInt32) : BaseIO Bool

end NumLean.KernelLang.Host.Par
