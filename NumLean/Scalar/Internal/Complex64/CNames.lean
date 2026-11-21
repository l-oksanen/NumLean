module

public import NumLean.Scalar.Complex64
public import NumLean.Scalar.Internal.Float64.CNames
public import NumLean.Kernel.MapExpr.ComplexC

/-!
# C spelling of `Complex64` kernels

The `ComplexMapCNames` table of C99 `<complex.h>` (`Float64` parts) for
`ComplexMapExpr.toCExpr`, with literals `CMPLX(<re>, <im>)` in exact hexadecimal.
-/

@[expose] public section

namespace NumLean

/-- The C99 `<complex.h>` names for `ComplexMapExpr.toCExpr` at `Complex64`. -/
def ComplexMapCNames.cComplex64 : ComplexMapCNames Float64 Complex64 where
  real := MapCNames.cFloat64
  lit z := s!"CMPLX({Float64.toCHexLiteral z.re}, {Float64.toCHexLiteral z.im})"
  make := "CMPLX"
  re := "creal"
  im := "cimag"
  cabs := "cabs"
  conj := "conj"

end NumLean
