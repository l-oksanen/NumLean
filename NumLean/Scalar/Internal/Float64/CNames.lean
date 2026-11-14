module

public import NumLean.Scalar.Internal.Float64.Basic
public import NumLean.Interfaces.Kernel.CExpr

/-!
# C spelling of `Float64` kernels

The `KernelCNames` table of C99 `double` for `KernelExpr.toCExpr`, with exact hexadecimal literals.
-/

@[expose] public section

namespace NumLean

/-- `x` as a C99 hexadecimal floating constant (exact, `double`). -/
def Float64.toCHexLiteral (x : Float64) : String :=
  KernelCNames.cHexFloatLiteral 11 52 "" x.toBits.toNat

/-- The C99 `double` names for `KernelExpr.toCExpr`. -/
def KernelCNames.cFloat64 : KernelCNames Float64 where
  lit := Float64.toCHexLiteral
  abs := "fabs"
  sqrt := "sqrt"
  exp := "exp"
  log := "log"
  sin := "sin"
  cos := "cos"
  min := "fmin"
  max := "fmax"

end NumLean
