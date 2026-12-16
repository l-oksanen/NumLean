/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Lib.Examples.Blas
public meta import Tests.Kernel.Lib.Examples.Blas

/-!
# `kernel_precompile`: its errors

The errors of the command that registers the code of a kernel (`NumLean/Kernel/Host/Jit/Register.lean`), each where it is given: a
term that is no kernel, a scalar that is not of the host, a target that no launch looks for, a kernel that no backend prints. Those
of `@[jit_precompile]` are in `Tests/Kernel/Host/JitPrecompile.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.Errors

open NumLean.KernelLang NumLean.Tests.KernelLang.Examples

/-- No kernel. -/
def three : Nat := 3
/--
error: kernel_precompile: not a kernel:
  three
-/
#guard_msgs in
kernel_precompile three at Float64
/--
error: kernel_precompile: the host scalars are `Float32` and `Float64`, not `UInt8`
-/
#guard_msgs in
kernel_precompile axpyK at UInt8
/--
error: kernel_precompile: no launch looks for the target `avx2`; the targets are `avx512f`, `avx2,fma`, and the default one without `(target …)`
-/
#guard_msgs in
kernel_precompile axpyK at Float64 (target "avx2")

/-- A primitive that is not one of NumLean's library: it has no text. -/
def fakeOne : Prim [] .real where
  name := "fakeOne"
  spec := fun _ => 1

/-- `out[i] = fakeOne()`. -/
def callFake : ElemKernel .real :=
  { sig := { params := [], bufs := [.real] }, body := .ret (.call fakeOne (fun i => i.elim0)) }
/--
error: kernel_precompile: the kernel
  callFake.toKernel
has no C: a call of the primitive `fakeOne`, which is not one of NumLean's library (`LibOp`): no backend prints it
-/
#guard_msgs in
kernel_precompile callFake at Float64

end NumLean.Tests.KernelLang.Host.Errors
