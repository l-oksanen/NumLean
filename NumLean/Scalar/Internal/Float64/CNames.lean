module

public import NumLean.Scalar.Float64
public import NumLean.Kernel.MapExpr.C

/-!
# C spelling of `Float64` kernels

The `MapCNames` table of C99 `double` for `MapExpr.toCExpr`, with exact hexadecimal literals.
-/

@[expose] public section

namespace NumLean

/-- `x` as a C99 hexadecimal floating constant (exact, `double`). -/
def Float64.toCHexLiteral (x : Float64) : String :=
  MapCNames.cHexFloatLiteral 11 52 "" x.toBits.toNat

/-- The C99 `double` names for `MapExpr.toCExpr`. -/
def MapCNames.cFloat64 : MapCNames Float64 where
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
