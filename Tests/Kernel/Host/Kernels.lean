/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import Tests.Kernel.Codegen.Kernels
public meta import Tests.Kernel.Codegen.Kernels
public import Tests.Kernel.Lib.Examples.Blas
public meta import Tests.Kernel.Lib.Examples.Blas
public import Tests.Kernel.Lib.Examples.Update
public meta import Tests.Kernel.Lib.Examples.Update
public import Tests.Kernel.Lib.Examples.Gemm
public meta import Tests.Kernel.Lib.Examples.Gemm

/-!
# Compiled kernels for the tests of the host backend

`@[kernel_extern]` on the kernels of `Tests/Kernel/Codegen/Kernels.lean`, of `Tests/Kernel/Lib/Examples/` and of
`NumLean/Kernel/Lib/`:
per-element kernels, store kernels, work-group programs, a family, and one kernel with a second build for wider
vectors. `Tests/Kernel/Host/Launch.lean` launches them.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean.Tests.KernelLang.Codegen
open NumLean.Tests.KernelLang.Examples

attribute [kernel_extern] zooReal zooVec spmv hashed meshK wangHash xorshift edges scramble mix
  mixedAxes twoSteps sharedVecs

attribute [kernel_extern] axpyK outerK axpyS gemvS

attribute [kernel_extern] cosLitK powK

/-- The exponential of the components of a small array: neighbouring calls. -/
@[kernel_extern] def expVecK : ElemKernel (.vec 4) := elemVecK .exp

/-- The cosine of the components of a small array: neighbouring calls. -/
@[kernel_extern] def cosVecK : ElemKernel (.vec 4) := elemVecK .cos

/-- The reduction with lanes of `2 ^ 2` entries. -/
@[kernel_extern] def sumLanes2 : Kernel := sumLanes 2

/-- The register-blocked matrix product with vector loads of two scalars. -/
@[kernel_extern] def gemmRegA : Kernel := gemmReg 1 2 1 1 2 2

/-- The register-blocked matrix product with work-groups of 2 x 2 work items. -/
@[kernel_extern] def gemmRegC : Kernel := gemmReg 2 2 1 2 1 1

/-- The matrix product by tiles of 2 x 2 work items. -/
@[kernel_extern] def gemmTiled2 : Kernel := gemmTiled 2

/-- A family: `y := a x + y` through two layouts of `r` axes, the members `0, …, 3` compiled. -/
@[kernel_extern (members := 3)] def axpyFam (r : Nat) : StoreKernel := updN .axpy r

/-- A kernel with a second build for a CPU with AVX-512. -/
@[kernel_extern (wide := "avx512f")] def axpyWide : ElemKernel .real := axpyK

/-- A kernel with two outputs of different extents: `out0[gid] := a x[gid]`, `out1[gid + 2] := x[gid] + a`. -/
@[kernel_extern] def twoOuts : Kernel :=
  kernel% (a : real) [x] -> [p, q] items 1 =>
    p[gid] := a * x[gid]
    q[gid + 2] := x[gid] + a

end NumLean.Tests.KernelLang.Host
