/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Complex.Lib.Strip
public import NumLean.Kernel.Host.Jit.Register
public meta import NumLean.Kernel.Complex.Lib.Dense
public meta import NumLean.Kernel.Complex.Lib.Strip
public meta import NumLean.Kernel.Host.Jit.Precompile

/-!
# The kernels of the complex products, compiled with the library

The gathers, the reductions and the products of a complex scalar. `Kernel/Host/Precompiled.lean` says what this list is for and which targets a kernel gets. There are no definitions and no
theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-! ### The complex scalars (`Complex/Ops.lean`, `Complex/Ops/Products.lean`, `Complex/Ops/Strips.lean`)

`Float32` is the scalar of the parts of `Complex32`, `Float64` of those of `Complex64`. -/

attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6)] cgatherN.built
attribute [jit_precompile Float32, Float64] couterK.built cdotK.built csumK.built cgemvK.builtPlain cgemvK.builtConj
  cgemmK.builtNN cgemmK.builtCN cgemmK.builtNC cgemmK.builtCC cuntile16.built cuntileV8.built
attribute [jit_precompile Float32] cuntile32.built
attribute [jit_precompile Float32 (target "avx512f", "avx2,fma", "default")] cgemmStrip32.builtNN cgemmStrip32.builtCN
  cgemmStrip32.builtNC cgemmStrip32.builtCC
attribute [jit_precompile Float32, Float64 (target "avx512f", "avx2,fma", "default")] cgemmStrip16.builtNN cgemmStrip16.builtCN
  cgemmStrip16.builtNC cgemmStrip16.builtCC
-- at `Float32` the C compiler makes a loop of `avx2,fma` that is 1.4 times slower than the one of the default target (AVX, FMA)
attribute [jit_precompile Float32 (target "avx512f", "default")] cgemvStrip8.builtPlain cgemvStrip8.builtConj
attribute [jit_precompile Float64 (target "avx512f", "avx2,fma", "default")] cgemvStrip8.builtPlain cgemvStrip8.builtConj

end NumLean.KernelLang
