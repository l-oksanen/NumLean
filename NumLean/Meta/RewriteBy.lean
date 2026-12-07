/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public meta import Lean

/-!
# The `rewrite_by` term syntax

The term syntax `e rewrite_by <conv sequence>` (with optional `assuming` binders) elaborates to `e`
rewritten by the `conv` sequence, together with the proof of the equality.
-/

@[expose] public section

namespace NumLean

open Lean.Parser.Tactic.Conv
open Lean.Elab.Tactic.Conv

open Lean Elab Term Meta

meta def elabConvRewrite (e : Expr) (assumptions : Array Syntax) (stx : TSyntax `conv) : TermElabM (Expr × Expr) := do
  elabBinders assumptions fun as => do
  let (rhs, eq) ← mkConvGoalFor e

  let goals ← Tactic.run eq.mvarId! do

    let (lhsNew, proof) ← convert e (Tactic.evalTactic stx)
    if let .some a := as.find? (fun a => lhsNew.containsFVar a.fvarId!) then
      throwError "rewritten expression can't contain assumption {← ppExpr a}"
    updateLhs lhsNew proof
    return ()

  if goals.length = 0 then
    throwError "this is a bug in `rewrite_by`"

  if goals.length > 1 then
    throwError s!"error in `rewrite_by`, unsolved goals {← goals.mapM (fun g => do ppExpr (← g.getType))}"

  (goals[0]!).refl

  return (← instantiateMVars rhs, ← mkLambdaFVars as (← instantiateMVars eq))

syntax:1 term "rewrite_by" (" assuming" bracketedBinder*)?  convSeq : term

elab_rules : term
| `($x:term rewrite_by $[assuming $as*]? $rw:convSeq) => do
  let x ← elabTerm x none
  let as := as.getD #[]
  synthesizeSyntheticMVarsNoPostponing
  let (x',_eq) ← elabConvRewrite x as (← `(conv| ($rw)))
  return x'
