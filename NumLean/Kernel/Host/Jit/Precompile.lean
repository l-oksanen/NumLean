/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.Collect
public meta import NumLean.Kernel.Host.Jit.Collect
public import NumLean.Kernel.Host.Jit.Register
public meta import NumLean.Kernel.Host.Jit.Register

/-!
# `@[jit_precompile …]`: the kernels that a declaration launches, compiled with the module

```lean
@[jit_precompile Float32, Float64 (d := 2, 3) (p := 1, 2)]     -- code generic in the scalar: every combination
@[jit_precompile Float64 ((d, p) := (2, 1), (3, 2))]           -- these combinations
@[jit_precompile Float64 (_ := 1, 2, 3)]                       -- a number that the launch computes at run time
@[jit_precompile Float64 (B := _)]                             -- the launches that depend on `B` stay with the JIT
@[jit_precompile]                                              -- a declaration at a concrete scalar
attribute [jit_precompile Float32, Float64 (op := .axpy) (r := 1, 2) (rowMajor := false)] updN    -- a family of kernels
```

The kernels that the declaration launches (`Host.Jit.kernelsOf`) are compiled with the module as the JIT would compile them, and
registered under their text when the module is initialised (`Host.Jit.registerEntry`), so their launches need no C compiler where the
program runs. **The declaration is not changed**: the attribute cannot change a result, and a kernel it misses is compiled at
run time. Kernels with equal texts are compiled once, also when they belong to declarations of two modules, one
importing the other. The kernels are evaluated when the module is compiled, so it imports the modules they are defined in
with `public meta import` too.

A declaration that the body calls, which launches kernels and is neither looked through (`@[jit_unfold]`) nor precompiled at
the scalar, is a warning: its launches are not compiled here.

**The linter** `linter.numlean.jitSites` warns at a definition that launches kernels itself (`JitUnfold.launchesItself`) and has
neither attribute. Off by default; on inside NumLean (`lakefile.lean`). `set_option linter.numlean.jitSites false in` also silences the
warning of the attribute.

There are no theorems, and nothing is trusted here beyond the registration (`Host/Jit/Register.lean`).
-/

public meta section

namespace NumLean.KernelLang.Host.Jit

open Lean Meta Elab Term
open NumLean.KernelLang

register_option linter.numlean.jitSites : Bool := {
  defValue := false
  descr := "warn at the definitions that launch kernels which are not compiled with a module (`@[jit_precompile …]`) and \
    are not looked through (`@[jit_unfold]`)"
}

/-- One choice of the values of several parameters. Not a tuple of Lean: the macros of an attribute are expanded before it is
read, and `(2, 1)` would be `Prod.mk 2 1`. -/
syntax jitRow := "(" term,+ ")"

/-- The values of a parameter that `@[jit_precompile …]` compiles; `_` in the place of the parameter for a number computed at
run time, and in the place of a value for "not compiled with the module". -/
syntax jitValues := "(" (ident <|> hole) " := " term,+ ")"

/-- The values of several parameters together. -/
syntax jitRows := atomic("(" "(") ident,+ ")" " := " jitRow,+ ")"

/-- `@[jit_precompile Float32, Float64 (d := 2, 3)]`: see `NumLean/Kernel/Host/Jit/Precompile.lean`. -/
syntax (name := jitPrecompileAttr) "jit_precompile" (ppSpace ident),* (ppSpace (jitRows <|> jitValues))* : attr

/-- The scalar of a name, at which the kernels are compiled. -/
def scalarOf (s : Syntax) : MetaM (Attr.PrecInfo) := do
  match s.getId with
  | `Float32 => pure ⟨``Prec.f32, ``Float32, "32"⟩
  | `Float64 | `Float => pure ⟨``Prec.f64, ``Float64, "64"⟩
  | n => throwErrorAt s "`@[jit_precompile]`: the host scalars are `Float32` and `Float64`, not `{n}` (another attribute goes \
      before `jit_precompile`)"

/-- The host scalar that the term `R` is, if it is one. -/
def hostScalar? (R : Lean.Expr) : MetaM (Option Attr.PrecInfo) := do
  let R ← whnfR R
  if R.isConstOf ``Float32 then return some ⟨``Prec.f32, ``Float32, "32"⟩
  if R.isConstOf ``Float then return some ⟨``Prec.f64, ``Float64, "64"⟩
  return none

/-- The listed values of an attribute. -/
structure Listed where
  /-- By parameter, or by parameters listed together: the choices, each a value or `none` (`_`) per parameter. -/
  choices : List (List (List (Name × Option Lean.Expr))) := []
  /-- The values of a number computed at run time. -/
  holes : List Nat := []

/-- All ways to choose one element of every list. -/
def choices {α : Type} : List (List (List α)) → List (List α)
  | [] => [[]]
  | xs :: r => xs.flatMap fun x => (choices r).map (x ++ ·)

/-- Elaborate the listed values for the declaration `n`. -/
def elabListed (n : Name) (stxs : Array Syntax) : TermElabM Listed := do
  let type := (← getConstInfo n).type
  let names := type.getForallBinderNames
  -- the value `t` of the parameter `x`, at the type of `x` when that depends on no other parameter
  let value (x : TSyntax `ident) (t : Term) : TermElabM (Name × Option Lean.Expr) := do
    let some i := names.findIdx? (· == x.getId)
      | throwErrorAt x "`{.ofConstName n}` has no parameter `{x.getId}`"
    if t.raw.isOfKind ``Lean.Parser.Term.hole then return (x.getId, none)
    let ty ← forallTelescope type fun xs _ => do
      let ty ← inferType xs[i]!
      return if ty.hasFVar || ty.hasLevelParam then none else some ty
    withRef t do
      let e ← elabTermEnsuringType t ty
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar || e.hasFVar then throwErrorAt t "the value is not closed:{indentExpr e}"
      return (x.getId, some e)
  let mut out : Listed := {}
  for stx in stxs do
    match stx with
    | `(jitValues| ($x:ident := $ts,*)) =>
      out := { out with choices := out.choices ++ [← ts.getElems.toList.mapM fun t => return [← value x t]] }
    | `(jitValues| ($_:hole := $ts,*)) =>
      unless out.holes.isEmpty do throwErrorAt stx "the values of a number computed at run time are listed twice"
      let vs ← ts.getElems.toList.mapM fun t => match t.raw.isNatLit? with
        | some v => pure v
        | none => throwErrorAt t "a number computed at run time: list natural numbers"
      out := { out with holes := vs }
    | `(jitRows| (($xs,*) := $rows,*)) =>
      let xs := xs.getElems
      let rows ← rows.getElems.toList.mapM fun row => do
        let `(jitRow| ($es,*)) := row | throwUnsupportedSyntax
        let es := es.getElems
        unless es.size == xs.size do throwErrorAt row "{xs.size} values expected, one per parameter"
        (xs.zip es).toList.mapM fun (x, e) => value x e
      out := { out with choices := out.choices ++ [rows] }
    | _ => throwUnsupportedSyntax
  return out

/-- **Compile the kernels that the declaration `n` launches with the module** (see the module documentation), at the scalars
named by `scalars`, for every choice of the listed values. Returns the number of kernels added. -/
def precompile (n : Name) (scalars : Array Syntax) (values : Array Syntax) : TermElabM Nat := do
  let ci ← getConstInfo n
  let type := ci.type
  -- a definition with an error has its message
  if type.hasSorry || (ci.value?.any (·.hasSorry)) then return 0
  let precs ← scalars.mapM fun s => (scalarOf s : MetaM _)
  let listed ← elabListed n values
  let generic := (← scalarParam? type).isSome
  let isFamily ← forallTelescope type fun _ r => do
    let r ← whnfR r
    return r.isConstOf ``Kernel || r.isAppOf ``ElemKernel || r.isAppOf ``StoreKernel
  if precs.isEmpty && (generic || isFamily) then
    throwError "`{.ofConstName n}` is {if generic then "generic in the scalar" else "a family of kernels"}: list the scalars, \
      `@[jit_precompile Float32, Float64]`"
  let runs : List (Option Lean.Expr) := if generic then precs.toList.map fun p => some (mkConst p.real) else [none]
  let all := choices listed.choices
  let mut added := 0
  let mut missed : Array Name := #[]
  let mut texts : Array (Array Lean.Expr) := #[]
  let mut i := 0
  for R in runs do
    for vals in all do
      let skip := vals.filterMap fun (x, v) => if v.isNone then some x else none
      let vals := vals.filterMap fun (x, v) => v.map (x, ·)
      let (ks, ms) ← kernelsOf n R vals skip listed.holes
      texts := texts.push (ks.map (·.2))
      for m in ms do
        let covers := match JitUnfold.precompiled? (← getEnv) m, R with
          | some ss, some R => ss.isEmpty || ss.contains R.constName!
          | some _, none => true
          | none, _ => false
        unless covers || missed.contains m do missed := missed.push m
      for (S, k) in ks do
        let at' ← match S with
          | none => pure precs
          | some S => match ← hostScalar? S with
            | some p =>
              unless precs.isEmpty || precs.any (·.real == p.real) do
                throwError "`{.ofConstName n}` launches the kernel{indentExpr k}\nat `{.ofConstName p.real}`, which is not listed"
              pure #[p]
            | none => throwError "`{.ofConstName n}` launches the kernel{indentExpr k}\nat the scalar `{S}`, which is not a host \
                scalar (`Float32`, `Float64`): no code can be compiled for it"
        for p in at' do
          -- a name of the module: two modules may compile kernels of declarations of one name
          let mut base := (← getMainModule) ++ privateToUserName n ++ Name.mkSimple s!"jitEntry_{i + 1}"
          while (← getEnv).contains (base ++ `registered) do
            i := i + 1
            base := (← getMainModule) ++ privateToUserName n ++ Name.mkSimple s!"jitEntry_{i + 1}"
          let isNew ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do registerEntry base k p
          if isNew then
            i := i + 1
            added := added + 1
  if texts.all (·.isEmpty) && listed.choices.all (·.all (·.all (·.2.isSome))) && missed.isEmpty then
    throwError "`{.ofConstName n}` launches no kernel: no call of a field of `KernelOps` is reached through the constants that are \
      looked through (`@[jit_unfold]`), and no call of a declaration whose launches are not compiled yet"
  let quiet := (← getOptions).get? linter.numlean.jitSites.name == some false
  unless quiet do
    if all.length > 1 && texts.size > 1 && (texts.toList.take all.length).all (· == texts[0]!) then
      logWarning m!"every choice of the listed values gives the same kernels of `{.ofConstName n}`: the parameters that are listed \
        are parameters of the launches, not of the kernels"
    for m in missed do
      logWarning m!"`{.ofConstName n}` calls `{.ofConstName m}`, which launches kernels that are not compiled with a module: give \
        it `@[jit_precompile …]`, or `@[jit_unfold]` to compile its kernels here"
  modifyEnv fun env => JitUnfold.precompiledExt.addEntry env (n, (precs.map (·.real)).toList)
  return added

initialize registerBuiltinAttribute {
  name := `jitPrecompileAttr
  descr := "compile the kernels that the declaration launches with the module"
  applicationTime := .afterCompilation
  add := fun n stx kind => do
    unless kind == .global do throwError "`@[jit_precompile]` is a global attribute"
    unless stx.isOfKind ``jitPrecompileAttr do throwUnsupportedSyntax
    discard <| (precompile n stx[1].getSepArgs stx[2].getArgs).run'.run' }

/-- The declarations that a command made, each with its name in the source. -/
def newDecls (t : InfoTree) : List (Name × Syntax) :=
  t.collectNodesBottomUp fun _ i _ acc => match i with
    | .ofTermInfo ti => if ti.isBinder && ti.expr.isConst then (ti.expr.constName!, ti.stx) :: acc else acc
    | _ => acc

/-- **The linter** `linter.numlean.jitSites` (see the module documentation). -/
def jitSitesLinter : Linter where
  run := withSetOptionIn fun _ => do
    unless linter.numlean.jitSites.get (← getOptions) && (← getInfoState).enabled do return
    if (← get).messages.hasErrors then return
    let env ← getEnv
    let mut news : Array (Name × Syntax) := #[]
    for t in ← getInfoTrees do
      for (n, ref) in newDecls t do
        unless news.any (·.1 == n) do news := news.push (n, ref)
    for (n, ref) in news do
      -- a function local to another definition of the command is a part of that definition
      if news.any (fun (m, _) => m != n && m.isPrefixOf n) then continue
      if JitUnfold.isUnfolded env n || (JitUnfold.precompiled? env n).isSome then continue
      if JitUnfold.launchesItself env n then
        Linter.logLint linter.numlean.jitSites ref m!"`{.ofConstName n}` launches kernels that are not compiled with the module: at \
          `Float32` and `Float64` the first launch compiles them (the JIT). Compile them with `@[jit_precompile Float32, Float64]`, \
          or leave them to its callers with `@[jit_unfold]`"

initialize addLinter jitSitesLinter

end NumLean.KernelLang.Host.Jit
