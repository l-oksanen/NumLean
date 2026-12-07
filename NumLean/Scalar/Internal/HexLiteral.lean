/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init

/-!
# C99 hexadecimal floating constants

`HexLiteral.ofBits` prints an IEEE binary bit pattern as a C99 hexadecimal floating constant, which a C or
OpenCL compiler converts exactly (decimal printing would be lossy). `Float64.toCHexLiteral` and
`Float32.toCHexLiteral` (`Scalar/Float64.lean`, `Scalar/Float32.lean`) are its two instances; the code
generator of the kernel language prints every literal with them.
-/

@[expose] public section

namespace NumLean.HexLiteral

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
def ofBits (expBits mantBits : Nat) (suffix : String) (bits : Nat) : String :=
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

end NumLean.HexLiteral
