module

public import Init.Data.Float.Float32
public import NumLean.Interfaces.Kernel.CExpr

/-!
# C spelling of `Float32` kernels

The `KernelCNames` table of C99 `float` for `KernelExpr.toCExpr`, with exact hexadecimal literals
(suffix `f`).
-/

@[expose] public section

namespace NumLean

/-- `x` as a C99 hexadecimal floating constant (exact, `float`, suffix `f`). -/
def Float32.toCHexLiteral (x : Float32) : String :=
  KernelCNames.cHexFloatLiteral 8 23 "f" x.toBits.toNat

/-- The C99 `float` names for `KernelExpr.toCExpr`. -/
def KernelCNames.cFloat32 : KernelCNames Float32 where
  lit := Float32.toCHexLiteral
  abs := "fabsf"
  sqrt := "sqrtf"
  exp := "expf"
  log := "logf"
  sin := "sinf"
  cos := "cosf"
  min := "fminf"
  max := "fmaxf"

end NumLean
