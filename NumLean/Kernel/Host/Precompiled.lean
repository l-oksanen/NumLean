/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Precompiled.ComplexProducts
public import NumLean.Kernel.Host.Precompiled.ComplexUpdate
public import NumLean.Kernel.Host.Precompiled.Gemm
public import NumLean.Kernel.Host.Precompiled.Reduce
public import NumLean.Kernel.Host.Precompiled.Update

/-!
# The kernels of the tensor algebra, compiled with the library

The operations of `Kernel/Ops/` launch through `KernelOps`, on the host the JIT. The kernels that the tensor algebra of the host
launches are compiled here, when the library is built, at `Float32` and `Float64` (`@[jit_precompile]`,
`Host/Jit/Precompile.lean`): a program needs no C compiler for them, and their first launch compiles nothing. The text is the one
the JIT would compile, so nothing but the time of the first launch depends on this list: a kernel that is missing here (a layout of
more than six normalised axes) is compiled at run time.

Every kernel is built for the default target and for `avx2,fma`; those whose loops gain from vectors of 512 bits also for
`avx512f` (`docs/performance/host.md`). The families are listed for the ranks `0` to `6`, the number of axes after the
normalisation.

The lists are in the modules of `Host/Precompiled/`, several so that their C compiles in parallel. There are no definitions and no
theorems.
-/
