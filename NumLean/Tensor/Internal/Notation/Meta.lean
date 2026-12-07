/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.BasicLemmas
public meta import Lean

/-!
# Meta helpers shared by the tensor notations

`Internal/Notation/Elab.lean` (`⊞`, tensor literals, `X^[I]`) and `Internal/Notation/Slice.lean`
(`x[a:b, i]&`) both read
a tensor type or an index type at elaboration time. The helpers they share are here once:

* `isAtom` recognises an atom of a syntax tree;
* `natLitValue?` reads a numeral from an expression that is not syntactically a literal;
* `tensorType?` splits `Tensor X I` into `(X, I)`;
* `IndexShape` and `indexShape?` read the shape of an index type built from `Unit`, `Fin n` and
  `×`, in `MetaM`, so that the pretty printer can use them too.
-/

@[expose] public section

namespace NumLean
namespace Tensor

open Lean Meta

/-- Whether `stx` is the atom `value`. -/
meta def isAtom (value : String) : Syntax → Bool
  | .atom _ value' => value == value'
  | _ => false

/-- The value of a numeral, after `whnf` and, if that is not enough, `reduce`. -/
meta partial def natLitValue? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  match e with
  | .lit (.natVal n) => pure (some n)
  | _ => do
      let e ← reduce e
      match e with
      | .lit (.natVal n) => pure (some n)
      | _ => pure none

/-- `(X, I)` for a type that reduces to `Tensor X I`. -/
meta def tensorType? (type : Expr) : MetaM (Option (Expr × Expr)) := do
  let type ← whnf type
  let fn := type.getAppFn
  unless fn.isConstOf ``Tensor do
    return none
  let args := type.getAppArgs
  if h : 2 ≤ args.size then
    return some (args[0], args[1])
  return none

/-- The shape of an index type built from `Unit`, `Fin n` and `×`: the dimension expression of
each `Fin` leaf, with its value when it is a numeral. -/
inductive IndexShape where
  | unit
  | leaf (dim : Expr) (value? : Option Nat)
  | prod (left right : IndexShape)

/-- Reads `I` as an `IndexShape`, unfolding with `whnf` at each level. -/
meta partial def indexShape? (I : Expr) : MetaM (Option IndexShape) := do
  let I ← whnf (← instantiateMVars I)
  if I.isConstOf ``Unit then
    return some .unit
  let (fn, args) := I.getAppFnArgs
  if fn == ``Fin then
    if _h : 0 < args.size then
      let dim := args.back!
      return some (.leaf dim (← natLitValue? dim))
  if fn == ``Prod then
    if _h : 2 ≤ args.size then
      match ← indexShape? args[args.size - 2]!, ← indexShape? args[args.size - 1]! with
      | some left, some right => return some (.prod left right)
      | _, _ => pure ()
  return none

/-- The numeral dimensions of the leaves from left to right, if there is a leaf and every
dimension is a numeral. -/
meta def IndexShape.dims? : IndexShape → Option (List Nat)
  | .unit => none
  | .leaf _ value? => value?.map fun n => [n]
  | .prod left right => do pure ((← left.dims?) ++ (← right.dims?))

end Tensor
end NumLean
