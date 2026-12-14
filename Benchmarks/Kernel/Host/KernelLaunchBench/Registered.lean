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
# The entries of the launches of `Kernels`, compiled with this module

Several kernels in one module (`docs/design/kernel-launch.md`): a program that imports it finds them in the table of the
JIT, also with `NUMLEAN_JIT=off`.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchProto.Registered

open NumLean.KernelLang

launch_constants Kernel.run Kernel.runNew Kernel.runInPlace ElemKernel.run ElemKernel.runFlat ElemKernel.runArr
  StoreKernel.run StoreKernel.runNew StoreKernel.runInPlace KernelElem.run NumLean.Tensor.ofFnK bz.jitOfFn_1 Ops.update

launch_precompile Float64, Float32 in bz
launch_precompile Float64, Float32 (d := 1, 2, 3) in valueLaunch
launch_precompile Float64 (_ := 1, 2, 3) in updLaunch
launch_precompile Float64 in composed
launch_precompile Float64 (op := .mul, .set) (r := 1, 2) (rowMajor := false) in updN

end NumLean.Benchmarks.Host.LaunchProto.Registered
