/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.Register
public import NumLean.Kernel.Lib.ScatterRed
public import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Lib.Update.Layout
public meta import NumLean.Kernel.Host.Jit.Precompile
public meta import NumLean.Kernel.Lib.ScatterRed
public meta import NumLean.Kernel.Lib.Update
public meta import NumLean.Kernel.Lib.Update.Layout

/-!
# The kernels of the updates, compiled with the library

The updates and the scatter-add of a real scalar. `Kernel/Host/Precompiled.lean` says what this list is for and which targets a kernel gets. There are no definitions and no
theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-! ### The updates (`Ops/Update.lean`) -/

attribute [jit_precompile Float32, Float64 (op := .axpy) (r := 0, 1, 2, 3, 4, 5, 6) (rowMajor := false)
  (target "avx512f", "avx2,fma", "default")] updN
attribute [jit_precompile Float32, Float64 (op := .set, .mul) (r := 0, 1, 2, 3, 4, 5, 6) (rowMajor := false)] updN
attribute [jit_precompile Float32, Float64 (op := .set, .xpby) (r := 0, 1, 2, 3, 4, 5, 6) (rowMajor := true)] updN

attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6)] scalN

attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6) (target "avx512f", "avx2,fma", "default")] axpySelfN

attribute [jit_precompile Float32, Float64 (target "avx512f", "avx2,fma", "default")] scalS

/-! ### The ordered scatter-add (`Ops/ScatterAdd.lean`) -/

attribute [jit_precompile Float32, Float64 (p := 0, 1, 2, 3, 4, 5, 6)] scatterRedN

end NumLean.KernelLang
