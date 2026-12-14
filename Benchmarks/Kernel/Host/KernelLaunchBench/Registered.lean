/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Benchmarks.Kernel.Host.KernelLaunchBench.Kernels
public meta import Benchmarks.Kernel.Host.KernelLaunchBench.Kernels

/-!
# The entries of the launches of the benchmark, compiled with this module

`kernel_precompile` for the kernels of `KernelLaunchBench/Kernels.lean`: a program that imports this module launches them without
a C compiler, also with `NUMLEAN_JIT=off`.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.KernelLaunchBench

open NumLean.KernelLang

kernel_precompile bz.ofFnK_1, pointValue 2 cellBound, updN .axpy 1 at Float64

end NumLean.Benchmarks.Host.KernelLaunchBench
