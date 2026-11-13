module

public import NumLean.Interfaces.Fold
public import Lean.Elab.BuiltinDo.Basic
public import Lean.Parser.Do
public import Lean.PrettyPrinter.Delaborator

@[expose] public section

namespace NumLean
namespace Meta.ForAll

open Lean Lean.Elab Lean.Elab.Do Lean.Meta Lean.Parser.Term

meta def mkMProdMkN (es : Array Expr) (u : Level) : MetaM (Expr × Expr) := do
  if h : es.size > 0 then
    let mut tuple := es.back
    let mut tupleTy ← inferType tuple
    let mut es := es.pop
    for _ in 0...es.size do
      let e := es.back!
      let ty ← inferType e
      tuple := mkApp4 (mkConst ``MProd.mk [u]) ty tupleTy e tuple
      tupleTy := mkApp2 (mkConst ``MProd [u]) ty tupleTy
      es := es.pop
    return (tuple, tupleTy)
  else
    return (mkConst ``PUnit.unit [mkLevelSucc u], mkConst ``PUnit [mkLevelSucc u])

private meta def getMProdFields (tuple tupleTy : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let tupleTy ← instantiateMVarsIfMVarApp tupleTy
  let_expr c@MProd fstTy sndTy := tupleTy
    | throwError "Internal error: Expected MProd, got {tuple} of type {tupleTy}"
  let fst := mkApp3 (mkConst ``MProd.fst c.constLevels!) fstTy sndTy tuple
  let snd := mkApp3 (mkConst ``MProd.snd c.constLevels!) fstTy sndTy tuple
  return (fst, fstTy, snd, sndTy)

private meta def bindMutVarsFromMProd (vars : List Name) (tupleVar : FVarId) (k : DoElabM Expr) : DoElabM Expr :=
  do go vars tupleVar (← tupleVar.getType) #[]
where
  go vars tupleVar tupleTy letFVars := do
    let tuple := mkFVar tupleVar
    match vars with
    | [] => mkLetFVars letFVars (← k)
    | [x] =>
        withLetDecl x tupleTy tuple fun x => do mkLetFVars (letFVars.push x) (← k)
    | x :: xs => do
        let (fst, fstTy, snd, sndTy) ← getMProdFields tuple tupleTy
        withLetDecl x fstTy fst fun x => do
        withLetDecl (← tupleVar.getUserName) sndTy snd fun rest => do
          go xs rest.fvarId! sndTy (letFVars |>.push x |>.push rest)

/-- `for_all [h :] x in xs do body`: loop without `break` and `return` over `xs`, with the mutable
variables of the loop as the state. It elaborates to `Fold.fold` (`Interfaces/Fold/Basic.lean`), so
the loop is lawful through `LawfulFold`.

The binder may be `(i : Fin n)`: `for_all (i : Fin n) in 0...n do body` is the loop over the `Nat`
range `0...n` (the range must be a `Nat` range with upper bound `n`), whose body starts with
`let i : Fin n := ⟨j, h.2⟩`; the name `h` of the membership proof is `h :` if given. -/
syntax (name := doForAll)
  "for_all " optional(atomic(ident " : ")) term " in " termBeforeDo " do " doSeq : doElem

/-- `for_all_fast [h :] x in xs do body`: like `for_all`, but elaborates to `ForAllIn'.forAllIn'`
(`Interfaces/Fold/ForAllIn.lean`), whose state type is a class parameter, so a state of several
mutable variables (an `MProd`) runs an arity loop with unboxed components.

The binder may be `(i : Fin n)`: `for_all_fast (i : Fin n) in 0...n do body` is the loop over the
`Nat` range `0...n` (the range must be a `Nat` range with upper bound `n`), whose body starts with
`let i : Fin n := ⟨j, h.2⟩`; the name `h` of the membership proof is `h :` if given. -/
syntax (name := doForAllFast)
  "for_all_fast " optional(atomic(ident " : ")) term " in " termBeforeDo " do " doSeq : doElem

/-- The pattern of `for_all`/`for_all_fast` is an identifier: a hole becomes a fresh identifier, any
other pattern a fresh identifier and a `match` at the start of the body. Returns the identifier
and the body. -/
meta def expandForAllPattern (pattern : Term) (body : TSyntax ``Lean.Parser.Term.doSeq) :
    MacroM (Ident × TSyntax ``Lean.Parser.Term.doSeq) := do
  if pattern.raw.isIdent then
    pure (⟨pattern⟩, body)
  else if pattern.raw.isOfKind ``Lean.Parser.Term.hole then
    pure (← Term.mkFreshIdent pattern, body)
  else
    let x ← Term.mkFreshIdent pattern
    pure (x, ← `(doSeq| match $x:term with | $pattern => $body))

/-- The binder `(i : Fin n)` of `for_all`/`for_all_fast`: the loop runs over a `Nat` index `j` with
the membership proof `h'` (`h` if given, a fresh name otherwise), and `i` is `⟨j, h'.2⟩ : Fin n`,
`h'.2 : j < upper` being the upper half of the `Std.Rco` membership. The body becomes a nested
`do`, so that its mutable variables stay reassignable. Returns `j`, `h'` and the new body. -/
meta def expandForAllFinBinder (h? : Option Ident) (i : Ident) (n : Term)
    (body : TSyntax ``Lean.Parser.Term.doSeq) :
    MacroM (Ident × Ident × TSyntax ``Lean.Parser.Term.doSeq) := do
  let j : Ident := ⟨← `(j)⟩
  let h' ← match h? with
    | some h => pure h
    | none => pure ⟨← `(h)⟩
  pure (j, h', ← `(doSeq| let $i:ident : Fin $n := ⟨$j, ($h').2⟩
                          do $body))

@[macro doForAll] meta def expandDoForAll : Macro := fun stx => do
  match stx with
  | `(doForAll| for_all $[$_ : ]? $_:ident in $_ do $_) =>
      Macro.throwUnsupported
  | `(doForAll| for_all $[$h? : ]? ($i:ident : Fin $n) in $xs do $body) =>
      let (j, h', body) ← expandForAllFinBinder h? i n body
      `(doElem| for_all $h' : $j:ident in $xs do $body)
  | `(doForAll| for_all $[$h? : ]? $pattern in $xs do $body) =>
      let (x, body) ← expandForAllPattern pattern body
      `(doElem| for_all $[$h? : ]? $x:ident in $xs do $body)
  | _ => Macro.throwUnsupported

@[macro doForAllFast] meta def expandDoForAllFast : Macro := fun stx => do
  match stx with
  | `(doForAllFast| for_all_fast $[$_ : ]? $_:ident in $_ do $_) =>
      Macro.throwUnsupported
  | `(doForAllFast| for_all_fast $[$h? : ]? ($i:ident : Fin $n) in $xs do $body) =>
      let (j, h', body) ← expandForAllFinBinder h? i n body
      `(doElem| for_all_fast $h' : $j:ident in $xs do $body)
  | `(doForAllFast| for_all_fast $[$h? : ]? $pattern in $xs do $body) =>
      let (x, body) ← expandForAllPattern pattern body
      `(doElem| for_all_fast $[$h? : ]? $x:ident in $xs do $body)
  | _ => Macro.throwUnsupported

/-- Control info of the loop body of `for_all`/`for_all_fast`, named by `keyword`: neither `break`
nor `return` is allowed, and the loop itself has one regular exit. -/
meta def forAllControlInfo (keyword : String) (stx : Syntax)
    (body : TSyntax ``Lean.Parser.Term.doSeq) : TermElabM ControlInfo := do
  let info ← inferControlInfoSeq body
  if info.breaks then
    throwErrorAt stx m!"`{keyword}` does not support `break`; use `for` for early exit"
  if info.returnsEarly then
    throwErrorAt stx m!"`{keyword}` does not support `return` from the loop body"
  return { info with numRegularExits := 1, breaks := false, continues := false, returnsEarly := false }

@[doElem_control_info NumLean.Meta.ForAll.doForAll]
meta def inferForAllControlInfo : ControlInfoHandler := fun stx => do
  let `(doForAll| for_all $[$_ : ]? $_:ident in $_ do $body) := stx | throwUnsupportedSyntax
  forAllControlInfo "for_all" stx body

@[doElem_control_info NumLean.Meta.ForAll.doForAllFast]
meta def inferForAllFastControlInfo : ControlInfoHandler := fun stx => do
  let `(doForAllFast| for_all_fast $[$_ : ]? $_:ident in $_ do $body) := stx | throwUnsupportedSyntax
  forAllControlInfo "for_all_fast" stx body

/-- Elaboration of `for_all`/`for_all_fast` (named by `keyword`): the loop body becomes a function
`fun x h state => …` of the index, the membership proof and the `MProd` of the loop's mutable
variables, and the loop is `target xs init body` (`Fold.fold` or `ForAllIn'.forAllIn'`). -/
meta def elabDoForAllCore (keyword : String) (target : Name) (stx : Syntax)
    (h? : Option Ident) (x : Ident) (xs : Term) (body : TSyntax ``Lean.Parser.Term.doSeq)
    (dec : DoElemCont) : DoElabM Expr := do
  checkMutVarsForShadowing #[x]

  let mi := (← read).monadInfo
  unless ← isDefEq mi.m (mkConst ``Id [mi.u]) do
    throwErrorAt stx m!"`{keyword}` is currently supported only in pure `Id` do-blocks"

  let xsTy ← mkFreshExprMVar (mkSort (mi.u.succ)) (userName := `ρ)
  let xs ← Term.elabTermEnsuringType xs xsTy

  let info ← forAllControlInfo keyword stx body
  let mutVars := (← read).mutVars
  let loopMutVars := mutVars.filter fun x => info.reassigns.contains x.getId
  let loopMutVarNames := (loopMutVars.map (·.getId)).toList

  unless ← isDefEq dec.resultType (← mkPUnit) do
    logError m!"Type mismatch. `{keyword}` loops have result type {← mkPUnit}, but the rest of the `do` sequence expected {dec.resultType}."

  let useLoopMutVars : TermElabM (Array Expr) := do
    let mut defs := #[]
    for x in loopMutVars do
      let defn ← getLocalDeclFromUserName x.getId
      Term.addTermInfo' x.ident defn.toExpr
      discard <| Term.ensureHasType (mkSort (mi.u.succ)) defn.type
      defs := defs.push defn.toExpr
    return defs

  let (preS, σ) ← mkMProdMkN (← useLoopMutVars) mi.u

  let idxTy ←
    match (← whnf (← instantiateMVars xsTy)) with
    | .app (.const ``Std.Rco _) idxTy => pure idxTy
    | _ => mkFreshExprMVar (mkSort (mi.u.succ)) (userName := `α)
  let uIdx ← getDecLevel idxTy
  let memInst ← synthInstance (mkApp2 (mkConst ``Membership [uIdx, mi.u]) idxTy xsTy)
  let hxTy (idx : Expr) : Expr :=
    mkApp5 (mkConst ``Membership.mem [uIdx, mi.u]) idxTy xsTy memInst xs idx

  let s ← mkFreshUserName `__s
  let anonH ← mkFreshUserName `__h
  let xh : Array (Name × (Array Expr → DoElabM Expr)) := match h? with
    | some h => #[(x.getId, fun _ => pure idxTy), (h.getId, fun xs => pure (hxTy xs[0]!))]
    | none => #[(x.getId, fun _ => pure idxTy), (anonH, fun xs => pure (hxTy xs[0]!))]

  let bodyFn ←
    withLocalDeclsD xh fun xh => do
    withLocalDecl s .default σ (kind := .implDetail) fun loopS => do
    let bodyExpr ←
      bindMutVarsFromMProd loopMutVarNames loopS.fvarId! do
      let bodyResultType := σ
      let nextState : DoElabM Expr := do
        let (tuple, _tupleTy) ← mkMProdMkN (← useLoopMutVars) mi.u
        mkPureApp bodyResultType tuple
      let breakCont : DoElabM Expr :=
        throwErrorAt stx m!"`{keyword}` does not support `break`; use `for` for early exit"
      let returnCont ← getReturnCont
      let returnCont := { returnCont with k := fun _ =>
        throwErrorAt stx m!"`{keyword}` does not support `return` from the loop body" }
      withDoBlockResultType bodyResultType do
      enterLoopBody breakCont nextState returnCont do
        elabDoSeq body { dec with k := nextState, kind := .duplicable }
    let bodyVal ← mkAppM ``Id.run #[bodyExpr]
    mkLambdaFVars (xh.push loopS) bodyVal

  let folded ← mkAppM target #[xs, preS, bodyFn]
  let γ := (← read).doBlockResultType
  let rest ←
    withLocalDeclD s σ fun postS => do
    mkLambdaFVars #[postS] <| ← do
      bindMutVarsFromMProd loopMutVarNames postS.fvarId! do
        dec.continueWithUnit

  mkBindApp σ γ folded rest

@[doElem_elab NumLean.Meta.ForAll.doForAll] meta def elabDoForAll : DoElab := fun stx dec => do
  let `(doForAll| for_all $[$h? : ]? $x:ident in $xs do $body) := stx | throwUnsupportedSyntax
  elabDoForAllCore "for_all" ``NumLean.Fold.fold stx h? x xs body dec

@[doElem_elab NumLean.Meta.ForAll.doForAllFast] meta def elabDoForAllFast : DoElab := fun stx dec => do
  let `(doForAllFast| for_all_fast $[$h? : ]? $x:ident in $xs do $body) := stx | throwUnsupportedSyntax
  elabDoForAllCore "for_all_fast" ``NumLean.ForAllIn'.forAllIn' stx h? x xs body dec

end Meta.ForAll
end NumLean
