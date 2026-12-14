/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Benchmarks.Kernel.Host.LaunchProto
public meta import Benchmarks.Kernel.Host.LaunchProto
public import Benchmarks.Kernel.Host.LaunchProtoUse.Kernels
public meta import Benchmarks.Kernel.Host.LaunchProtoUse.Kernels

/-!
# The entries of the three launches, compiled with this module

Four kernels in one module (`docs/design/kernel-launch.md`): a program that imports it finds them in the table of the
JIT, also with `NUMLEAN_JIT=off`.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchProto.Registered

open NumLean.KernelLang

set_option launchProto.time true

entry_precompile bz.ofFnK_1.toKernel, updN.built .axpy 1, updN.built .axpy 2, pointValue.built 2 at Float64
entry_precompile bz.ofFnK_1.toKernel at Float32

end NumLean.Benchmarks.Host.LaunchProto.Registered
