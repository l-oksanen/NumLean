/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib
public import NumLean.Kernel.Complex.Lib.RealAction
public import NumLean.Kernel.Host.Jit.Register
public meta import NumLean.Kernel.Complex.Lib
public meta import NumLean.Kernel.Complex.Lib.RealAction
public meta import NumLean.Kernel.Host.Jit.Precompile

/-!
# The kernels of the complex updates, compiled with the library

The updates of a complex scalar and the real action on complex tensors. `Kernel/Host/Precompiled.lean` says what this list is for and which targets a kernel gets. There are no definitions and no
theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-! ### The complex scalars (`Complex/Ops.lean`, `Complex/Ops/Products.lean`, `Complex/Ops/Strips.lean`)

`Float32` is the scalar of the parts of `Complex32`, `Float64` of those of `Complex64`. -/

attribute [jit_precompile Float32, Float64 (op := .axpy, .mul, .scal, .set, .add, .xpby) (r := 0, 1, 2, 3, 4, 5, 6)] cupdN.built
/-! ### The real action on `Complex64` tensors (`Host/Complex/RealAction.lean`) -/

attribute [jit_precompile Float64 (target "avx512f", "avx2,fma", "default")] scalFlatS.built axpyFlatS.built

end NumLean.KernelLang
