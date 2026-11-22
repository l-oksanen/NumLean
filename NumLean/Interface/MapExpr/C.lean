module

public import NumLean.Interface.MapExpr.Basic
public import NumLean.Scalar.Float32
public import NumLean.Scalar.Float64

/-!
# Printing kernel expressions as C expressions

`MapExpr.toCExpr` renders a `MapExpr` as a fully parenthesised C99 /
OpenCL C expression over the names `v0, v1, …` (input elements) and `p0, p1, …` (parameters). The
scalar's spelling of literals and functions is supplied by a `MapCNames`; `MapCNames.cFloat64` and
`MapCNames.cFloat32` are the C99 tables. NumLeanOpenCL prints the kernels of its element-wise maps (`kmap`) with
it and a table of its own; NumLean's compiled code does not use it (the kernel of a map is `MapExpr.elemKernel`,
`Kernel/Lib/Map.lean`, printed by `Kernel/Codegen/`).

Literals of floating point types are printed as C99 hexadecimal floating constants
(`Float64.toCHexLiteral`, `Float32.toCHexLiteral`), which a C or OpenCL compiler converts exactly;
decimal printing would be lossy.
-/

@[expose] public section

namespace NumLean

/-- The C/OpenCL spelling of a scalar type `K` for `MapExpr.toCExpr`: how a literal is printed
and the names of the C functions standing for the `ROps` operations.

This only feeds the reference printer. The device backend picks its own names: C's `fmin`/`fmax`
do not propagate NaN, unlike `ROps.min`/`ROps.max`, so a backend that needs the exact semantics
must not use the tables of this file as they are. -/
structure MapCNames (K : Type) where
  /-- Print a literal constant. -/
  lit : K → String
  /-- The C function for `ROps.abs`. -/
  abs : String
  /-- The C function for `ROps.sqrt`. -/
  sqrt : String
  /-- The C function for `ROps.exp`. -/
  exp : String
  /-- The C function for `ROps.log`. -/
  log : String
  /-- The C function for `ROps.sin`. -/
  sin : String
  /-- The C function for `ROps.cos`. -/
  cos : String
  /-- The C function for `ROps.min`. -/
  min : String
  /-- The C function for `ROps.max`. -/
  max : String

/-- The tree `k` as a fully parenthesised C expression: input element `i` is `v{i}`, parameter `i`
is `p{i}`, and literals and function names come from `names`. -/
def MapExpr.toCExpr {K : Type} {nvar nparam : Nat} (k : MapExpr K nvar nparam)
    (names : MapCNames K) : String :=
  match k with
  | .var i => s!"v{i}"
  | .param i => s!"p{i}"
  | .lit c => names.lit c
  | .add a b => s!"({a.toCExpr names} + {b.toCExpr names})"
  | .sub a b => s!"({a.toCExpr names} - {b.toCExpr names})"
  | .mul a b => s!"({a.toCExpr names} * {b.toCExpr names})"
  | .div a b => s!"({a.toCExpr names} / {b.toCExpr names})"
  | .neg a => s!"(-{a.toCExpr names})"
  | .abs a => s!"{names.abs}({a.toCExpr names})"
  | .sqrt a => s!"{names.sqrt}({a.toCExpr names})"
  | .exp a => s!"{names.exp}({a.toCExpr names})"
  | .log a => s!"{names.log}({a.toCExpr names})"
  | .sin a => s!"{names.sin}({a.toCExpr names})"
  | .cos a => s!"{names.cos}({a.toCExpr names})"
  | .min a b => s!"{names.min}({a.toCExpr names}, {b.toCExpr names})"
  | .max a b => s!"{names.max}({a.toCExpr names}, {b.toCExpr names})"

/-- The C99 `double` names for `MapExpr.toCExpr`, with exact hexadecimal literals. -/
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

/-- The C99 `float` names for `MapExpr.toCExpr`, with exact hexadecimal literals (suffix `f`). -/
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
