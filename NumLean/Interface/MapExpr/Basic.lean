/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.ROps
public import Mathlib.Data.Fin.VecNotation

/-!
# `MapExpr`: the tree of an element-wise map of real scalars

`MapExpr K nvar nparam` is a small expression tree over a real scalar type `K` with `nvar` input
elements and `nparam` captured scalars (parameters). A backend that runs an element-wise map as a
single kernel prints the tree; a host backend ignores it. `MapExpr.eval` gives its meaning in
terms of `ROps K`, and `IsMap k params f` states that the tree `k` computes `f`.

Design rules:

* **Only real scalars.** The constructors are the `ROps` operations the kernels need; there are no
  element indices, array reads, casts or complex scalars.
* **Indexed by arity, total.** `var : Fin nvar → _` and `param : Fin nparam → _` make every tree
  well formed by construction, so `eval` is total and there is no `WellFormed` predicate.

The equations of `eval` at each constructor (`eval_add`, …) and `MapExpr.Lemmas.isMap₁_iff`, `isMap₂_iff`
are in `Interface/MapExpr/BasicLemmas.lean`; the tactic `compile_map` that finds the tree of a function is in
`Interface/MapExpr/Compile.lean`.
-/

@[expose] public section

namespace NumLean

/-- An expression over `nvar` input elements and `nparam` parameters of the real scalar type `K`.

No `BEq` or `Hashable` instance is derived on purpose: `Float` `==` identifies `-0` and `0` and
makes NaN unequal to itself, so a cache of compiled kernels must key on the printed C string, not
on the tree. -/
inductive MapExpr (K : Type) (nvar nparam : Nat) : Type where
  /-- The `i`-th input element. -/
  | var (i : Fin nvar) : MapExpr K nvar nparam
  /-- The `i`-th captured scalar parameter. -/
  | param (i : Fin nparam) : MapExpr K nvar nparam
  /-- A literal constant `c`. -/
  | lit (c : K) : MapExpr K nvar nparam
  /-- Addition, `+` of `K` (`Add`). -/
  | add (a b : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Subtraction, `-` of `K` (`Sub`). -/
  | sub (a b : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Multiplication, `*` of `K` (`Mul`). -/
  | mul (a b : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Division, `/` of `K` (`Div`). -/
  | div (a b : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Negation, unary `-` of `K` (`Neg`). -/
  | neg (a : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Absolute value, `ROps.abs`. -/
  | abs (a : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Square root, `ROps.sqrt`. -/
  | sqrt (a : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Exponential, `ROps.exp`. -/
  | exp (a : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Natural logarithm, `ROps.log`. -/
  | log (a : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Sine, `ROps.sin`. -/
  | sin (a : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Cosine, `ROps.cos`. -/
  | cos (a : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Minimum, `ROps.min`. -/
  | min (a b : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- Maximum, `ROps.max`. -/
  | max (a b : MapExpr K nvar nparam) : MapExpr K nvar nparam
  /-- The power `a ^ n` (`MonoidOps.npow`), `n` a literal: at the floats the products for `n ≤ 3`
  (`Float64.powNat`), and so the kernel (`RUn.npow`). -/
  | npow (n : Nat) (a : MapExpr K nvar nparam) : MapExpr K nvar nparam
  deriving Repr

variable {K : Type} [ROps K] {nvar nparam : Nat}

namespace MapExpr

/-- The value of the tree `k` at the input elements `vars` and the parameters `params`. -/
def eval (k : MapExpr K nvar nparam) (vars : Fin nvar → K) (params : Fin nparam → K) : K :=
  match k with
  | .var i => vars i
  | .param i => params i
  | .lit c => c
  | .add a b => a.eval vars params + b.eval vars params
  | .sub a b => a.eval vars params - b.eval vars params
  | .mul a b => a.eval vars params * b.eval vars params
  | .div a b => a.eval vars params / b.eval vars params
  | .neg a => -a.eval vars params
  | .abs a => ROps.abs (a.eval vars params)
  | .sqrt a => ROps.sqrt (a.eval vars params)
  | .exp a => ROps.exp (a.eval vars params)
  | .log a => ROps.log (a.eval vars params)
  | .sin a => ROps.sin (a.eval vars params)
  | .cos a => ROps.cos (a.eval vars params)
  | .min a b => ROps.min (a.eval vars params) (b.eval vars params)
  | .max a b => ROps.max (a.eval vars params) (b.eval vars params)
  | .npow n a => a.eval vars params ^ n

end MapExpr

/-- The tree `k`, with the parameters `params`, computes the function `f` of the input elements:
`k.eval vars params = f vars` for every `vars`. Kept a plain `def` (not an `abbrev`): the
`compile_map` tactic unfolds it with `forallTelescopeReducing`. -/
def IsMap (k : MapExpr K nvar nparam)
    (params : Fin nparam → K) (f : (Fin nvar → K) → K) : Prop :=
  ∀ vars, k.eval vars params = f vars

/-- `IsMap` for a unary function `f : K → K` of the single input element. -/
def IsMap₁ (k : MapExpr K 1 nparam)
    (params : Fin nparam → K) (f : K → K) : Prop :=
  IsMap k params fun vars => f (vars 0)

/-- `IsMap` for a binary function `f : K → K → K` of the two input elements. -/
def IsMap₂ (k : MapExpr K 2 nparam)
    (params : Fin nparam → K) (f : K → K → K) : Prop :=
  IsMap k params fun vars => f (vars 0) (vars 1)

end NumLean
