module

public import Init.Data.Float.Float32
public import NumLean.Kernel.MapExpr.C

/-!
# C spelling of `Float32` kernels

The `MapCNames` table of C99 `float` for `MapExpr.toCExpr`, with exact hexadecimal literals
(suffix `f`).
-/

@[expose] public section

namespace NumLean

/-- `x` as a C99 hexadecimal floating constant (exact, `float`, suffix `f`). -/
def Float32.toCHexLiteral (x : Float32) : String :=
  MapCNames.cHexFloatLiteral 8 23 "f" x.toBits.toNat

/-- The C99 `float` names for `MapExpr.toCExpr`. -/
def MapCNames.cFloat32 : MapCNames Float32 where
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
