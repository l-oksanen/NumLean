module

public import NumLean.Scalar.Internal.Complex32.Basic
public import NumLean.Scalar.Internal.Float32.CNames
public import NumLean.Interfaces.Kernel.ComplexCExpr

/-!
# C spelling of `Complex32` kernels

The `ComplexKernelCNames` table of C99 `<complex.h>` (`Float32` parts) for
`ComplexKernelExpr.toCExpr`, with literals `CMPLXF(<re>, <im>)` in exact hexadecimal.
-/

@[expose] public section

namespace NumLean

/-- The C99 `<complex.h>` names for `ComplexKernelExpr.toCExpr` at `Complex32`. -/
def ComplexKernelCNames.cComplex32 : ComplexKernelCNames Float32 Complex32 where
  real := KernelCNames.cFloat32
  lit z := s!"CMPLXF({Float32.toCHexLiteral z.re}, {Float32.toCHexLiteral z.im})"
  make := "CMPLXF"
  re := "crealf"
  im := "cimagf"
  cabs := "cabsf"
  conj := "conjf"

end NumLean
