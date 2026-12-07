/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.KFun

/-!
# Primitives: the fused multiply-add and the hyperbolic tangent

The primitives of the library, called from kernels as `fma(a, x, y)` and `tanh(x)`:

* `Lib.fma`: NumLean's `ROps.fma a x y`. On floats it is `a * x + y` rounded once (`Float32.fma`, `Float.fma` on
  the host, the device's `fma`), so a launch of a kernel that calls it returns the bits of the reference
  semantics. On an exact model it is `a * x + y` (`Lib.Lemmas.fma_spec_real` over `ℝ`, `Lib/PrimLemmas.lean`);
* `Lib.tanh`: NumLean's `ROps.tanh x`. On the host it is the C library's `tanh`/`tanhf` (`__builtin_tanh`,
  `Codegen/Dialect.lean`), the functions that `Float.tanh` and `Float32.tanh` call, so a launch returns the bits of
  the reference semantics; a device prints its `tanh`.

The theorems are in `Lib/PrimLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Lib

/-- `fma(a, x, y)`: the fused multiply-add `ROps.fma a x y`, `a * x + y` rounded once on floats. -/
def fma : Prim [.real, .real, .real] .real where
  name := "fma"
  lib := some .fma
  spec xs := ROps.fma xs.1 xs.2.1 xs.2.2.1

/-- `tanh(x)`: the hyperbolic tangent `ROps.tanh x`. -/
def tanh : Prim [.real] .real where
  name := "tanh"
  lib := some .tanh
  spec xs := ROps.tanh xs.1

end Lib

end NumLean.KernelLang
