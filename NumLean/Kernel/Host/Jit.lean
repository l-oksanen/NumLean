/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.Annotation
public import NumLean.Kernel.Host.Jit.KernelOps
public import NumLean.Kernel.Host.Jit.Launch
public import NumLean.Kernel.Host.Jit.Map
public import NumLean.Kernel.Host.Jit.System
public import NumLean.Kernel.Host.Jit.Test
public import NumLean.Kernel.Host.Jit.Text

/-!
# Jit: kernels compiled on the host at run time

A kernel whose launch has no precompiled code at a host scalar (`Float32`, `Float64`) is compiled at its first
launch: its C text (the code of a group that `@[kernel_extern (parallel := true)]` compiles), a C compiler, a shared
library kept in a cache on disk, `dlopen`. What a launch must know about its scalar comes with the certificate
`HostScalar R Rs` (`Storage/HostScalar.lean`). The design, the costs and what is trusted: `docs/design/host-jit.md`.

* `Jit/Test`: the test of a launch as C, printed with the text of the kernel (`Host.Jit.testText`).
* `Jit/Text`: the stand-alone C text of a kernel (`Host.bodyText` and a prelude: no header, no undefined symbol),
  for a CPU target, and its key, a hash of the text.
* `Jit/System`: everything that depends on the operating system (with `c/numlean_jit.c`): the compiler, the cache
  on disk, the locks of a key (in the process) and of a file (between processes), the load, the resolution of a key.
* `Jit/Launch`: `Host.Jit.Prepared k` (a kernel with its plan, keys and the cell of its loaded code), the memo of
  the prepared kernel of a kernel object, and the uniform launch on the tuples of a signature
  (`Prepared.launch`, `runAt`, `runInPlace`), whose trusted implementation is `Prepared.launchImpl`.
* `Jit/KernelOps`: the host as the backend of code generic in the scalar: `instKernelOpsHost`, logically the
  interpreter, whose compiled code runs the JIT at a host scalar.
-/
