module

public import NumLean.Kernel.IR.KFun

/-!
# The hyperbolic tangent

`Lib.tanh` is the primitive `tanh(x)`: NumLean's `ROps.tanh x`. On the host it is the C library's `tanh`/`tanhf`
(`__builtin_tanh`, `Codegen/Dialect.lean`), the functions that `Float.tanh` and `Float32.tanh` call, so a launch
returns the bits of the reference semantics; a device prints its `tanh`.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Lib

/-- `tanh(x)`: the hyperbolic tangent `ROps.tanh x`. -/
def tanh : Prim [.real] .real where
  name := "tanh"
  tag := "tanh"
  spec xs := ROps.tanh xs.1

end Lib

end NumLean.KernelLang
