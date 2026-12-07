/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.MapExpr.Basic
public import NumLean.Interface.MapExpr.Complex
public import NumLean.Interface.MapExpr.Internal.Register

/-!
# The driver of the `compile_map` tactic

`evalCompileMap` runs the `compile_map` ruleset (`Interface/MapExpr/Internal/Compile/Rules.lean`,
`Interface/MapExpr/Internal/Compile/ComplexRules.lean`) on the main goal `IsMap k params f` or one of the
complex predicates. The syntax `compile_map` and its documentation are in `Interface/MapExpr/Compile.lean`.
-/

@[expose] public section

namespace NumLean

/-- Where the parameter data sit among the arguments of a `compile_map` goal: the number of
arguments `nargs`, the position `tree` of the tree, and one entry per parameter vector. -/
structure CompileKernelGoalArgs where
  /-- The number of arguments of the goal's predicate. -/
  nargs : Nat
  /-- The position of the tree `k`. -/
  tree : Nat
  /-- Per parameter vector `params : Fin nparam → T`: the positions of `nparam`, of `params` and
  of the scalar type `T` among the goal's arguments, and the position of `nparam` among the
  arguments of the tree's type. -/
  vectors : Array (Nat × Nat × Nat × Nat)

open Lean Meta Elab Tactic in
/-- The positions of the counts, the tree and the parameter vectors among the arguments of a
`compile_map` goal: `IsMap k params f` (`IsMap₁`, `IsMap₂`), one vector, or
`IsComplexMap k rparams cparams f` (`IsComplexMap₁`, `IsComplexMap₂`, `IsRealMap`,
`IsRealMap₁`), a real and a complex vector; `none` for any other goal. -/
meta def compileMapGoalArgs? (goalType : Expr) : Option CompileKernelGoalArgs :=
  match goalType.getAppFn.constName? with
  -- `@IsMap K _ nvar nparam k params f`
  | some ``IsMap => some { nargs := 7, tree := 4, vectors := #[(3, 5, 0, 2)] }
  -- `@IsMap₁ K _ nparam k params f`
  | some ``IsMap₁ | some ``IsMap₂ =>
    some { nargs := 6, tree := 3, vectors := #[(2, 4, 0, 2)] }
  -- `@IsComplexMap R K _ _ nvar nrparam ncparam k rparams cparams f`
  | some ``IsComplexMap | some ``IsRealMap =>
    some { nargs := 11, tree := 7, vectors := #[(5, 8, 0, 3), (6, 9, 1, 4)] }
  -- `@IsComplexMap₁ R K _ _ nrparam ncparam k rparams cparams f`
  | some ``IsComplexMap₁ | some ``IsComplexMap₂ | some ``IsRealMap₁ =>
    some { nargs := 10, tree := 6, vectors := #[(4, 7, 0, 3), (5, 8, 1, 4)] }
  | _ => none

open Lean Meta Elab Tactic in
/-- Runs the `compile_map` ruleset on the main goal.

The goal is `IsMap k params f` (or `IsMap₁`, `IsMap₂`), or one of the complex predicates
`IsComplexMap k rparams cparams f` (`IsComplexMap₁`, `IsComplexMap₂`, `IsRealMap`,
`IsRealMap₁`), where the counts (`nparam`, or `nrparam` and `ncparam`), `k` and the parameter
vectors are usually metavariables of the default argument's application. When the application sits
under a binder that the elaborator closed before running the tactic (a `fun c =>`, a `do` loop, a
`have`), these metavariables have been replaced by applied ones, `?k' c`, and the rules cannot
assign them: `?k' c =?= MapExpr.var ?i` fails because `?i` lives in the goal's context, which has
`c`. So the search runs on fresh metavariables created in the goal's local context, for each count,
the tree and each vector that is a metavariable or an applied one (the positions come from
`compileMapGoalArgs?`; the fresh tree's type has the fresh counts); the original ones are then
unified with the closed results (`?k' c =?= var 0` is a pattern), and the goal is assigned with its
own type as a hint (`mkExpectedTypeHint`). Any other goal is passed to the ruleset as it is. -/
meta def evalCompileMap : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let goalType ← instantiateMVars (← goal.getType)
  let search : TacticM Unit := evalTactic (← `(tactic|
    apply_rulesets (maxDepth := 1000) (assumption := false) [$(mkIdent `compile_map):ident]))
  let some shape := compileMapGoalArgs? goalType
    | search
  let args := goalType.getAppArgs
  unless args.size == shape.nargs do
    search
    return
  let flexible (e : Expr) : Bool := e.getAppFn.isMVar
  let counts := shape.vectors.map fun (iN, _, _, _) => args[iN]!
  let counts' ← counts.mapM fun n =>
    if flexible n then mkFreshExprMVar (mkConst ``Nat) else pure n
  let k := args[shape.tree]!
  let kType ← whnfR (← instantiateMVars (← inferType k))
  let mut kTypeArgs := kType.getAppArgs
  for (_, _, _, iT) in shape.vectors, n' in counts' do
    kTypeArgs := kTypeArgs.set! iT n'
  let k' ← if flexible k then mkFreshExprMVar (mkAppN kType.getAppFn kTypeArgs) else pure k
  let params := shape.vectors.map fun (_, iP, _, _) => args[iP]!
  let mut params' := #[]
  for (_, _, iS, _) in shape.vectors, n' in counts', p in params do
    params' := params'.push (← if flexible p then
      mkFreshExprMVar (← mkArrow (mkApp (mkConst ``Fin) n') args[iS]!) else pure p)
  let mut newArgs := args.set! shape.tree k'
  for (iN, iP, _, _) in shape.vectors, n' in counts', p' in params' do
    newArgs := (newArgs.set! iN n').set! iP p'
  let newType := mkAppN goalType.getAppFn newArgs
  let newGoal ← mkFreshExprSyntheticOpaqueMVar newType (← goal.getTag)
  setGoals [newGoal.mvarId!]
  search
  let unified ← (counts.zip counts').allM (fun (n, n') => isDefEq n n') <&&> isDefEq k k' <&&>
    (params.zip params').allM (fun (p, p') => isDefEq p p')
  unless unified do
    let paramsMsg := MessageData.joinSep
      ((← params'.mapM instantiateMVars).toList.map indentExpr) m!""
    throwError "compile_map: cannot assign the kernel{indentExpr (← instantiateMVars k')}
      with the parameters{paramsMsg}
to the goal{indentExpr goalType}"
  let proof ← instantiateMVars newGoal
  let proof := if proof.isAppOfArity ``id 2 then proof.appArg! else proof
  goal.assign (← mkExpectedTypeHint proof (← instantiateMVars goalType))
  setGoals []

end NumLean
