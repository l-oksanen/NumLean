module

public import NumLean.Scalar.Complex32
public import NumLean.Scalar.Internal.Float32.CNames
public import NumLean.Kernel.MapExpr.ComplexC

/-!
# C spelling of `Complex32` kernels

The `ComplexMapCNames` table of C99 `<complex.h>` (`Float32` parts) for
`ComplexMapExpr.toCExpr`, with literals `CMPLXF(<re>, <im>)` in exact hexadecimal.
-/

@[expose] public section

namespace NumLean

/-- The C99 `<complex.h>` names for `ComplexMapExpr.toCExpr` at `Complex32`. -/
def ComplexMapCNames.cComplex32 : ComplexMapCNames Float32 Complex32 where
  real := MapCNames.cFloat32
  lit z := s!"CMPLXF({Float32.toCHexLiteral z.re}, {Float32.toCHexLiteral z.im})"
  make := "CMPLXF"
  re := "crealf"
  im := "cimagf"
  cabs := "cabsf"
  conj := "conjf"

end NumLean
