/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Codegen.Kernels
public meta import Tests.Kernel.Codegen.Kernels
public import Tests.Kernel.Lib.Examples.Blas
public meta import Tests.Kernel.Lib.Examples.Blas
public import Tests.Kernel.Lib.Examples.Update
public meta import Tests.Kernel.Lib.Examples.Update
public import Tests.Kernel.Lib.Examples.Gemm
public meta import Tests.Kernel.Lib.Examples.Gemm

/-!
# Kernels of the tests of the host

Kernels made from those of `Tests/Kernel/Lib/Examples/` and of `NumLean/Kernel/Lib/` that the tests of this folder launch
(`Tests/Kernel/Host/Launch.lean`, beside the ones of `Tests/Kernel/Codegen/Kernels.lean`). None is registered by a module
(`@[jit_precompile]`), so the JIT compiles each at its first launch.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean.Tests.KernelLang.Codegen
open NumLean.Tests.KernelLang.Examples

/-- The exponential of the components of a small array: neighbouring calls. -/
def expVecK : ElemKernel (.vec 4) := elemVecK .exp

/-- The cosine of the components of a small array: neighbouring calls. -/
def cosVecK : ElemKernel (.vec 4) := elemVecK .cos

/-- The reduction with lanes of `2 ^ 2` entries. -/
def sumLanes2 : Kernel := sumLanes 2

/-- The register-blocked matrix product with vector loads of two scalars. -/
def gemmRegA : Kernel := gemmReg 1 2 1 1 2 2

/-- The register-blocked matrix product with work-groups of 2 x 2 work items. -/
def gemmRegC : Kernel := gemmReg 2 2 1 2 1 1

/-- The matrix product by tiles of 2 x 2 work items. -/
def gemmTiled2 : Kernel := gemmTiled 2

/-- `y := a x + y` through two layouts of `r` axes. -/
def axpyFam (r : Nat) : StoreKernel := updN .axpy r

end NumLean.Tests.KernelLang.Host
