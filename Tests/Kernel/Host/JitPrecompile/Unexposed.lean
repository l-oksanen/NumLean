/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.Kernel.Host.JitPrecompile.Kernels
public meta import Tests.Kernel.Host.JitPrecompile.Kernels

/-!
# `@[jit_precompile]` in a module that does not expose its definitions

The default of the module system: the public declarations of this file have types that another module sees, and bodies that it
does not. The attribute reads the bodies in this module. `hiddenRun` launches a member of a family of kernels whose body is not
exposed either, `hiddenOfFn` is a `Tensor.ofFnK`, `hiddenPrivate` launches a private kernel; `Tests/Kernel/Host/JitPrecompile.lean`
runs them without a compiler. `hiddenPlain` has no attribute.
-/

public section

namespace NumLean.Tests.KernelLang.Host.JitPrecompile

open NumLean NumLean.KernelLang NumLean.Tensor

variable {R Rs : Type} [RealModelOps R Rs]

/-- `c x - 2 s`, the number `c` static. -/
def hiddenKernel (c : Nat) : ElemKernel .real := kernel% (s : real) [x] => return real(↑(c)) * x[gid] - 2.0 * s

/-- A launch of an unexposed kernel. -/
@[jit_precompile Float32, Float64 (c := 3)]
def hiddenRun (c : Nat) (s : R) {n : Nat} (x : R^[n]) : R^[n] :=
  (hiddenKernel c).run (by exact (s, ())) (by exact (AnyBuf.ofTensor x, ())) (Fin n)

/-- A `Tensor.ofFnK`. -/
@[nospecialize, jit_precompile Float32, Float64]
def hiddenOfFn {n : Nat} (s : R) (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i] * s - 5.0

/-- `x / 4 + s`. -/
private def privateKernel : ElemKernel .real := kernel% (s : real) [x] => return x[gid] / 4.0 + s

/-- A launch of a private kernel. -/
@[jit_precompile Float32, Float64]
def hiddenPrivate {n : Nat} (s : R) (x : R^[n]) : R^[n] :=
  privateKernel.run (by exact (s, ())) (by exact (AnyBuf.ofTensor x, ())) (Fin n)

/-- A launch that nothing compiles, in a body that no other module sees. -/
def hiddenPlain {n : Nat} (s : R) (x : R^[n]) : R^[n] :=
  (hiddenKernel 4).run (by exact (s, ())) (by exact (AnyBuf.ofTensor x, ())) (Fin n)

end NumLean.Tests.KernelLang.Host.JitPrecompile
