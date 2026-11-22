module

public import NumLean.Kernel.MapExpr.C
public import NumLean.Kernel.MapExpr.Complex
public import NumLean.Scalar.Complex32
public import NumLean.Scalar.Complex64

/-!
# Printing complex kernel expressions as C expressions

`ComplexMapExpr.toCExpr` and `RealMapExpr.toCExpr` are the complex counterpart of
`MapExpr.toCExpr` (`Kernel/MapExpr/C.lean`): reference printers rendering the two sorts as fully
parenthesised C expressions over `v0, v1, …` (complex input elements), `p0, p1, …` (real
parameters) and `q0, q1, …` (complex parameters).

This is a reference printer in C99 `<complex.h>` spelling: complex `+ - * /` and unary `-` are the
infix operators of `double complex`. A backend without complex types (OpenCL C) prints its own
expression, as in the `fmin`/`fmax` caveat of `MapCNames`. `ComplexMapCNames.cComplex64` and
`ComplexMapCNames.cComplex32` are the C99 tables.
-/

@[expose] public section

namespace NumLean

/-- The C spelling of a real scalar type `R` and a complex scalar type `K` for
`ComplexMapExpr.toCExpr`. -/
structure ComplexMapCNames (R K : Type) where
  /-- Literals and functions of the real sort. -/
  real : MapCNames R
  /-- Print a complex literal constant. -/
  lit : K → String
  /-- The C function building a complex number from two reals (`CMPLX`), for `RCOps.make`. -/
  make : String
  /-- The C function for `RCOps.re` (`creal`). -/
  re : String
  /-- The C function for `RCOps.im` (`cimag`). -/
  im : String
  /-- The C function for `RCOps.cabs` (`cabs`). -/
  cabs : String
  /-- The C function for `star` (`conj`). -/
  conj : String

variable {R K : Type} {nvar nrparam ncparam : Nat}

mutual

/-- The complex tree `k` as a fully parenthesised C expression: input element `i` is `v{i}`,
complex parameter `i` is `q{i}`; literals and function names come from `names`. -/
def ComplexMapExpr.toCExpr (k : ComplexMapExpr R K nvar nrparam ncparam)
    (names : ComplexMapCNames R K) : String :=
  match k with
  | .var i => s!"v{i}"
  | .param i => s!"q{i}"
  | .lit c => names.lit c
  | .add a b => s!"({a.toCExpr names} + {b.toCExpr names})"
  | .sub a b => s!"({a.toCExpr names} - {b.toCExpr names})"
  | .mul a b => s!"({a.toCExpr names} * {b.toCExpr names})"
  | .div a b => s!"({a.toCExpr names} / {b.toCExpr names})"
  | .neg a => s!"(-{a.toCExpr names})"
  | .conj a => s!"{names.conj}({a.toCExpr names})"
  | .make a b => s!"{names.make}({a.toCExpr names}, {b.toCExpr names})"

/-- The real tree `k` as a fully parenthesised C expression: input element `i` is `v{i}`, real
parameter `i` is `p{i}`, complex parameter `i` is `q{i}`; literals and function names come from
`names`. -/
def RealMapExpr.toCExpr (k : RealMapExpr R K nvar nrparam ncparam)
    (names : ComplexMapCNames R K) : String :=
  match k with
  | .param i => s!"p{i}"
  | .lit c => names.real.lit c
  | .add a b => s!"({a.toCExpr names} + {b.toCExpr names})"
  | .sub a b => s!"({a.toCExpr names} - {b.toCExpr names})"
  | .mul a b => s!"({a.toCExpr names} * {b.toCExpr names})"
  | .div a b => s!"({a.toCExpr names} / {b.toCExpr names})"
  | .neg a => s!"(-{a.toCExpr names})"
  | .abs a => s!"{names.real.abs}({a.toCExpr names})"
  | .sqrt a => s!"{names.real.sqrt}({a.toCExpr names})"
  | .exp a => s!"{names.real.exp}({a.toCExpr names})"
  | .log a => s!"{names.real.log}({a.toCExpr names})"
  | .sin a => s!"{names.real.sin}({a.toCExpr names})"
  | .cos a => s!"{names.real.cos}({a.toCExpr names})"
  | .min a b => s!"{names.real.min}({a.toCExpr names}, {b.toCExpr names})"
  | .max a b => s!"{names.real.max}({a.toCExpr names}, {b.toCExpr names})"
  | .re a => s!"{names.re}({a.toCExpr names})"
  | .im a => s!"{names.im}({a.toCExpr names})"
  | .cabs a => s!"{names.cabs}({a.toCExpr names})"

end

/-- The C99 `<complex.h>` names for `ComplexMapExpr.toCExpr` at `Complex64`: literals
`CMPLX(<re>, <im>)` in exact hexadecimal. -/
def ComplexMapCNames.cComplex64 : ComplexMapCNames Float64 Complex64 where
  real := MapCNames.cFloat64
  lit z := s!"CMPLX({Float64.toCHexLiteral z.re}, {Float64.toCHexLiteral z.im})"
  make := "CMPLX"
  re := "creal"
  im := "cimag"
  cabs := "cabs"
  conj := "conj"

/-- The C99 `<complex.h>` names for `ComplexMapExpr.toCExpr` at `Complex32`: literals
`CMPLXF(<re>, <im>)` in exact hexadecimal. -/
def ComplexMapCNames.cComplex32 : ComplexMapCNames Float32 Complex32 where
  real := MapCNames.cFloat32
  lit z := s!"CMPLXF({Float32.toCHexLiteral z.re}, {Float32.toCHexLiteral z.im})"
  make := "CMPLXF"
  re := "crealf"
  im := "cimagf"
  cabs := "cabsf"
  conj := "conjf"

end NumLean
