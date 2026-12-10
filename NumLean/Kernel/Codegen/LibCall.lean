/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Codegen.C

/-!
# Calls of the C library in the C tree

`Codegen.libCall name ty args`, a call of the function `name` of the C library, its arguments behind `opaque` when it
is an elementary function (`elementaryFns`, `elemArg`), and `Codegen.npowC n a`, the power `a ^ n` as the float
scalars compute it. Used by the lowering, `Codegen/Lower.lean`; the dialects print a call (`Codegen/Dialect.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Codegen

/-- The elementary functions of the C library that a compiler may evaluate when it builds the kernel. -/
def elementaryFns : List String :=
  ["exp", "log", "sin", "cos", "tan", "tanh", "sinh", "cosh", "sqrt", "pow", "exp2", "log2", "log10", "expm1",
    "log1p", "asin", "acos", "atan", "atan2", "asinh", "acosh", "atanh", "cbrt", "erf", "erfc", "hypot"]

/-- **An argument of an elementary function**: as it is when it reads memory; otherwise behind `opaque`, so that no
compiler folds the call when it builds the kernel (a device folds with other bits than it computes at run time:
`Helper.opaque`). -/
def elemArg (a : C.Expr) : C.Expr := if a.reads then a else .call .opaque a.ty [a]

/-- A call of the function `name` of the C library on reals, its arguments behind `opaque` when it is an
elementary function. -/
def libCall (name : String) (ty : C.Ty) (args : List C.Expr) : C.Expr :=
  .call (.lib name) ty (if elementaryFns.contains name then args.map elemArg else args)

/-- **The power `a ^ n`**, as `Float64.powNat` and `Float32.powNat` compute it: `1`, `a`, `a * a`, `a * a * a` for
`n ≤ 3` (`C.share` computes `a` once), the C library's `pow` above, at the precision of the kernel (`powf` at
`Float32`: `pow` is a built-in of the host dialect, `Dialect.hostBuiltins`). -/
def npowC (n : Nat) (a : C.Expr) : C.Expr :=
  match n with
  | 0 => .atom (.litNat 1)
  | 1 => a
  | 2 => .bin .mul a a
  | 3 => .bin .mul (.bin .mul a a) a
  | n => libCall "pow" .real [a, .atom (.litNat n)]

end NumLean.KernelLang.Codegen
