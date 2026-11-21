module

public import NumLean.Kernel.IR.KFun

/-!
# Fused multiply-add

`Lib.fma` is the primitive `fma(a, x, y)`: NumLean's `ROps.fma a x y`. On floats it is `a * x + y` rounded once
(`Float32.fma`, `Float.fma` on the host, the device's `fma`), so a launch of a kernel that calls it returns the
bits of the reference semantics. On an exact model it is `a * x + y` (`Lib.Lemmas.fma_spec_real` over `ℝ`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Lib

/-- `fma(a, x, y)`: the fused multiply-add `ROps.fma a x y`, `a * x + y` rounded once on floats. -/
def fma : Prim [.real, .real, .real] .real where
  name := "fma"
  tag := "fma"
  spec xs := ROps.fma xs.1 xs.2.1 xs.2.2.1

/-- Over `ℝ` the fused multiply-add is the product followed by the sum. -/
theorem Lemmas.fma_spec_real (a x y : ℝ) : ROps.fma a x y = a * x + y := rfl

end Lib

end NumLean.KernelLang
