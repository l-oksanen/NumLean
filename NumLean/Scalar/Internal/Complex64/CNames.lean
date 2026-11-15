module

public import NumLean.Scalar.Internal.Complex64.Basic
public import NumLean.Scalar.Internal.Float64.CNames
public import NumLean.Interfaces.Kernel.ComplexCExpr

/-!
# C spelling of `Complex64` kernels

The `ComplexKernelCNames` table of C99 `<complex.h>` (`Float64` parts) for
`ComplexKernelExpr.toCExpr`, with literals `CMPLX(<re>, <im>)` in exact hexadecimal.
-/

@[expose] public section

namespace NumLean

/-- The C99 `<complex.h>` names for `ComplexKernelExpr.toCExpr` at `Complex64`. -/
def ComplexKernelCNames.cComplex64 : ComplexKernelCNames Float64 Complex64 where
  real := KernelCNames.cFloat64
  lit z := s!"CMPLX({Float64.toCHexLiteral z.re}, {Float64.toCHexLiteral z.im})"
  make := "CMPLX"
  re := "creal"
  im := "cimag"
  cabs := "cabs"
  conj := "conj"

end NumLean
