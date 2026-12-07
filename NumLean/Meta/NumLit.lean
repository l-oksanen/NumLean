/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean

/-!
# Numeric literals in elaborated terms

The syntactic tests for a numeric literal of a scalar type that the two front ends of the kernels share
(`compile_map`, `Interface/MapExpr/Compile.lean`, and `compile_ofFn`, `Kernel/OfFn/Compile.lean`):

* `NumLit.natLit? e`: the value of a raw natural literal or of `OfNat.ofNat _ n _`;
* `NumLit.sciLit? e`: the mantissa, the sign and the exponent of `OfScientific.ofScientific _ _ m s x` with raw
  natural literals `m`, `x` and `s` one of `Bool.true`, `Bool.false`;
* `NumLit.isNumLit e`: `e` is one of these, or `Neg.neg` of one of them (so that `-2.5` is one literal).

The tests do not look at the type, so they work at every scalar.
-/

@[expose] public section

namespace NumLean.NumLit

open Lean

/-- The value of a raw natural literal `n` or of `OfNat.ofNat _ n _` with a raw natural literal `n`. -/
def natLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then
           match e.appFn!.appArg! with
           | .lit (.natVal n) => some n
           | _ => none
         else none

/-- The arguments `m`, `s`, `x` of `OfScientific.ofScientific _ _ m s x` when `m` and `x` are raw natural literals
and `s` is `Bool.true` or `Bool.false`. -/
def sciLit? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``OfScientific.ofScientific 5 then
    let m := e.appFn!.appFn!.appArg!; let s := e.appFn!.appArg!; let x := e.appArg!
    if m.isRawNatLit && x.isRawNatLit && (s.isConstOf ``Bool.true || s.isConstOf ``Bool.false) then
      some (m, s, x)
    else none
  else none

/-- `OfNat.ofNat _ n _` with a raw natural literal `n`, or a scientific literal (`sciLit?`). -/
def isUnsigned (e : Expr) : Bool :=
  (e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.isRawNatLit) || (sciLit? e).isSome

/-- **Whether `e` is a numeric literal of a scalar type**, syntactically: `OfNat.ofNat _ n _`, a scientific literal
(`sciLit?`), or `Neg.neg` of one of these. -/
def isNumLit (e : Expr) : Bool :=
  isUnsigned e || (e.isAppOfArity ``Neg.neg 3 && isUnsigned e.appArg!)

end NumLean.NumLit
