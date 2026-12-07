/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Prim

/-!
# The primitives: what they compute

* `Lib.Lemmas.fma_spec_real`: over `ℝ` the fused multiply-add `Lib.fma` (`Lib/Prim.lean`) is the product followed
  by the sum.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Lib

/-- Over `ℝ` the fused multiply-add is the product followed by the sum. -/
theorem Lemmas.fma_spec_real (a x y : ℝ) : ROps.fma a x y = a * x + y := rfl

end Lib

end NumLean.KernelLang
