/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import Init.Data.Vector.Lemmas
public import Init.Data.Vector.OfFn
public import Init.Data.Vector.Zip

/-!
# `SetElem`: functional element update

`SetElem coll idx elem valid` is the update counterpart of `GetElem`: `setElem xs i v h` replaces the
element at `i` by `v`, and `setElem_valid` says that validity of indices is unchanged by an update.
`LawfulSetElem` states that a read after an update returns the new value at `i` and the old value
elsewhere (`getElem_setElem_eq`, `getElem_setElem_ne`).

* Notation: `x[i] := v` in `do` blocks (`x := setElem x i v _`, also `x[i]'h := v`), and the
  multi-index forms `xs[i, j, k]`, `xs[i, j]?`, `xs[i, j]!`, `xs[i, j]'h`, which index with a tuple.
* Instances: `SetElem cont (Fin n) elem` from the `Nat` instance of `cont`, and `SetElem`/`LawfulSetElem`
  for `Vector α n` indexed by `Nat`.

This file imports only `Lean` and `Init`.
-/

@[expose] public section

namespace NumLean

class SetElem (coll : Type u) (idx : Type v) (elem : outParam (Type w))
              (valid : outParam (coll → idx → Prop)) where
  setElem (xs : coll) (i : idx) (v : elem) (h : valid xs i := by get_elem_tactic) : coll
  setElem_valid {xs : coll} {i j : idx} {v : elem} {hi : valid xs i} :
    valid xs j ↔ valid (setElem xs i v hi) j

export SetElem (setElem setElem_valid)

open SetElem
class LawfulSetElem (coll : Type u) (idx : Type v)
    {elem : outParam (Type w)} {valid : outParam (coll → idx → Prop)}
    [SetElem coll idx elem valid] [GetElem coll idx elem valid] : Prop where
  getElem_setElem_eq (xs : coll) (i : idx) (v : elem) (h : valid xs i) :
    getElem (setElem xs i v h) i (setElem_valid.1 h) = v
  getElem_setElem_ne (xs : coll) (i j : idx) (v : elem) (hi : valid xs i) (hj) :
    i≠j → getElem (setElem xs i v hi) j (hj) = getElem xs j (setElem_valid.2 hj)

instance {cont elem dom} [SetElem cont Nat elem dom] :
    SetElem cont (Fin n) elem fun xs i => dom xs i where
  setElem xs i x h := setElem xs i.1 x (by grind)
  setElem_valid := by
    intros
    exact SetElem.setElem_valid (coll := cont) (idx := Nat)

/-- `Fin n` indices inherit the laws of the `Nat` ones: the `valid` predicates of core's
`GetElem cont (Fin n)` and of the `SetElem cont (Fin n)` above agree. -/
instance {cont elem dom} [GetElem cont Nat elem dom] [SetElem cont Nat elem dom]
    [LawfulSetElem cont Nat] : LawfulSetElem cont (Fin n) where
  getElem_setElem_eq xs i v h :=
    LawfulSetElem.getElem_setElem_eq (idx := Nat) xs i.1 v h
  getElem_setElem_ne xs i j v hi hj hne :=
    LawfulSetElem.getElem_setElem_ne (idx := Nat) xs i.1 j.1 v hi hj (fun h => hne (Fin.ext h))

@[simp]
theorem setElem_fin [SetElem cont Nat elem dom] (xs : cont) (i : Fin n) (x : elem) (h : dom xs i) :
  setElem xs i x h = setElem xs i.1 x h := by rfl

open Lean in
/-- Turn an array of terms in into a tuple. -/
private meta def mkTuple (xs : Array (TSyntax `term)) : MacroM (TSyntax `term) :=
  `(term| ($(xs[0]!), $(xs[1:]),*))

declare_syntax_cat tuple_index_stx (behavior := both)
syntax term : tuple_index_stx
syntax (priority := high) "[" tuple_index_stx ", " tuple_index_stx,* "]" : tuple_index_stx

open Lean in
mutual
/-- The tuple term `(i, is₁, …)` of a first index and the separated rest, with grouped indices
turned into nested tuples. -/
private meta partial def tupleIndexTerm (i : TSyntax `tuple_index_stx)
    (is : Syntax.TSepArray `tuple_index_stx ",") : MacroM (TSyntax `term) := do
  let mut items := #[← tupleIndexStxToTerm i]
  for i in is.getElems do
    items := items.push (← tupleIndexStxToTerm ⟨i⟩)
  mkTuple items

private meta partial def tupleIndexStxToTerm : TSyntax `tuple_index_stx → MacroM (TSyntax `term)
  | `(tuple_index_stx| [ $i:tuple_index_stx, $is:tuple_index_stx,* ] ) => tupleIndexTerm i is
  | `(tuple_index_stx| $i:term ) => pure i
  | _ => Macro.throwUnsupported
end

open Lean in
/-- Comma-index notation, lowered to ordinary `getElem` with a tuple index.

This intentionally only handles two or more top-level indices, so ordinary `xs[i]` remains Lean's
builtin get-element notation. Grouped indices such as `xs[[i,j],[k,l]]` elaborate to nested product
indices, e.g. `getElem xs ((i,j),(k,l)) (by get_elem_tactic)`. -/
macro (priority := high) xs:term noWs "[" i:tuple_index_stx ", " is:tuple_index_stx,* "]" : term => do
  let i ← tupleIndexTerm i is
  `(getElem $xs $i (by get_elem_tactic))

open Lean in
macro (priority := high + 1) xs:term noWs "[" i:tuple_index_stx ", " is:tuple_index_stx,* "]" noWs "?" : term => do
  let i ← tupleIndexTerm i is
  `(getElem? $xs $i)

open Lean in
macro (priority := high + 1) xs:term noWs "[" i:tuple_index_stx ", " is:tuple_index_stx,* "]" noWs "!" : term => do
  let i ← tupleIndexTerm i is
  `(getElem! $xs $i)

open Lean in
macro (priority := high + 1) xs:term noWs "[" i:tuple_index_stx ", " is:tuple_index_stx,* "]'" h:term : term => do
  let i ← tupleIndexTerm i is
  `(getElem $xs $i $h)

/-- The `do` statement `a[i] := x` expands to `a := setElem a i x (by get_elem_tactic)`. -/
macro (priority:=high) x:ident noWs "[" i:term "]" " := " xi:term : doElem => do
  `(doElem| $x:ident := setElem $x $i $xi (by get_elem_tactic))

/-- The `do` statement `a[i]'h := x` expands to `a := setElem a i x h`. -/
macro (priority:=high) x:ident noWs "[" i:term "]'" h:term " := " xi:term : doElem => do
  `(doElem| $x:ident := setElem $x $i $xi $h)

instance : SetElem (Vector α n) Nat α (fun _ i => i < n) where
  setElem xs i x h := xs.set i x h
  setElem_valid := by intros; simp

instance : LawfulSetElem (Vector α n) Nat where
  getElem_setElem_eq := by intros; simp [setElem]
  getElem_setElem_ne := by intros; simp_all [setElem]
