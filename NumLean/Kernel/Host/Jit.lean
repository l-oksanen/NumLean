/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.Collect
public import NumLean.Kernel.Host.Jit.Entry
public import NumLean.Kernel.Host.Jit.EntryLemmas
public import NumLean.Kernel.Host.Jit.KernelOps
public import NumLean.Kernel.Host.Jit.Launch
public import NumLean.Kernel.Host.Jit.Map
public import NumLean.Kernel.Host.Jit.Precompile
public import NumLean.Kernel.Host.Jit.Register
public import NumLean.Kernel.Host.Jit.System
public import NumLean.Kernel.Host.Jit.Text

/-!
# Jit: kernels compiled on the host at run time

A kernel whose launch has no precompiled code at a host scalar (`Float32`, `Float64`) is compiled at its first
launch: its C text (the code of a group that `@[kernel_extern (parallel := true)]` compiles), a C compiler, a shared
library kept in a cache on disk, `dlopen`. What a launch must know about its scalar comes with the certificate
`HostScalar R Rs` (`Storage/HostScalar.lean`). The design, the costs and what is trusted: `docs/design/host-jit.md`.

* `Jit/Entry`: the C that reads the arguments of a launch from Lean's objects and tests the launch, printed with the
  text of the kernel (`Host.Jit.entryPiece`).
* `Jit/Text`: the stand-alone C text of a kernel (`Host.bodyText` and a prelude: no header, no undefined symbol),
  for a CPU target, and its key, a hash of the text.
* `Jit/System`: everything that depends on the operating system (with `c/numlean_jit.c`): the compiler, the cache
  on disk, the locks of a key (in the process) and of a file (between processes), the load, the resolution of a key.
* `Jit/Launch`: `Host.Jit.Prepared k` (a kernel with the cell of its code), the memo of the prepared kernel of a
  kernel object, and the launches `launchWith`, `launchNewWith` through the entry.
* `Jit/Register`: `kernel_precompile k at Float64`: the text of a kernel compiled with a module, its entry put into the
  table of the process when the module is initialised.
* `Jit/Collect`: the closed kernels that a declaration launches, read from its definition.
* `Jit/Precompile`: `@[jit_precompile Float64 (d := 2, 3)]`: those kernels compiled with the module of the declaration, and the
  linter `linter.numlean.jitSites`.
* `Jit/KernelOps`: the host as the backend of code generic in the scalar: `instKernelOpsHost`, logically the
  interpreter, whose compiled code runs compiled kernels at a host scalar.
-/
