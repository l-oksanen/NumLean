module

public import NumLean.Interfaces.Kernel.Expr

/-!
# Printing kernel expressions as C expressions

`KernelExpr.toCExpr` is a reference printer: it renders a `KernelExpr` as a fully parenthesised C99 /
OpenCL C expression over the names `v0, v1, …` (input elements) and `p0, p1, …` (parameters). The
scalar's spelling of literals and functions is supplied by a `KernelCNames`.

Literals of floating point types are printed as C99 hexadecimal floating constants
(`KernelCNames.cHexFloatLiteral`), which a C or OpenCL compiler converts exactly; decimal printing
would be lossy.
-/

@[expose] public section

namespace NumLean

/-- The C/OpenCL spelling of a scalar type `K` for `KernelExpr.toCExpr`: how a literal is printed
and the names of the C functions standing for the `ROps` operations.

This only feeds the reference printer. The device backend picks its own names: C's `fmin`/`fmax`
do not propagate NaN, unlike `ROps.min`/`ROps.max`, so a backend that needs the exact semantics
must not use the tables of this file as they are. -/
structure KernelCNames (K : Type) where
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
def KernelExpr.toCExpr {K : Type} {nvar nparam : Nat} (k : KernelExpr K nvar nparam)
    (names : KernelCNames K) : String :=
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

namespace KernelCNames

/-- The fraction field `m` (`mantBits` bits) as hexadecimal digits: padded on the right to whole
hex digits, with trailing zero digits stripped. -/
def hexFraction (mantBits m : Nat) : String :=
  let digits := (mantBits + 3) / 4
  let padded := m <<< (4 * digits - mantBits)
  let s := String.ofList (Nat.toDigits 16 padded)
  let s := String.ofList (List.replicate (digits - s.length) '0') ++ s
  String.ofList (s.toList.reverse.dropWhile (· == '0')).reverse

/-- An IEEE binary floating point bit pattern (`expBits` exponent bits, `mantBits` fraction bits,
sign on top) as a C99 hexadecimal floating constant, which C99 §6.4.4.2 and OpenCL C convert
exactly.

* Normal values: `0x1.<hex fraction>p<±exponent>`, trailing zero digits stripped and the `.` dropped
  when nothing is left: `2.0 ↦ 0x1p+1`, `0.1 ↦ 0x1.999999999999ap-4`.
* Subnormals: `0x0.<hex fraction>p<emin>`; zero: `0x0p+0`.
* Negative values (`-0` included) in parentheses: `(-0x0p+0)`.
* `INFINITY`, `(-INFINITY)` and `NAN`.

`suffix` (`"f"` for `float`) is appended after the constant. -/
def cHexFloatLiteral (expBits mantBits : Nat) (suffix : String) (bits : Nat) : String :=
  let neg := (bits >>> (expBits + mantBits)) % 2 == 1
  let e := (bits >>> mantBits) % 2 ^ expBits
  let m := bits % 2 ^ mantBits
  let bias := 2 ^ (expBits - 1) - 1
  let wrap (body : String) : String := if neg then s!"(-{body})" else body
  let exponent (x : Int) : String := (if x < 0 then "-" else "+") ++ toString x.natAbs
  let frac := hexFraction mantBits m
  let dot := if frac.isEmpty then "" else "." ++ frac
  if e == 2 ^ expBits - 1 then
    if m == 0 then wrap "INFINITY" else "NAN"
  else if e == 0 then
    if m == 0 then wrap s!"0x0p+0{suffix}"
    else wrap s!"0x0{dot}p{exponent (1 - (bias : Int))}{suffix}"
  else
    wrap s!"0x1{dot}p{exponent ((e : Int) - bias)}{suffix}"

end KernelCNames

end NumLean
