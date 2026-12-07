/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.OfFn
public import NumLean.Kernel.OfFn.Internal.Meta
public meta import NumLean.Kernel.OfFn.Internal.Meta
public import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public meta import NumLean.Kernel.Host.Extern.Attr

/-!
# `compile_ofFn`: the launch of the compiled code, and the tactic

`Compile.evalOfFn` runs the translator (`Compile.compileOfFn`, `Internal/Meta.lean`) on the goal `OfFnKernel R f`
and fills its field `result`: at `Float32` and `Float64`, in a declaration, the launch of the C that
`@[kernel_extern]` compiles from the kernel (`Compile.hostLaunch?`); elsewhere `KernelElem.run`.
-/

public section

namespace NumLean.KernelLang

open Lean Meta Elab Lean.Elab.Tactic

/-- The extents of the axes of a launch over `J`: the `n` of its leaves `Fin n`. -/
meta partial def Compile.extents (J : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let J ← whnfR J
  if J.isAppOfArity ``Prod 2 then
    let some a ← extents J.appFn!.appArg! | return none
    let some b ← extents J.appArg! | return none
    return some (a ++ b)
  if J.isAppOfArity ``Fin 1 then return some #[J.appArg!]
  return none

/-- At `Float32` or `Float64`, in a declaration: the kernel declared as a constant `X` and compiled by
`@[kernel_extern]`, and the launch of its C on the operands, `ofLaunch J (X.launch<p> …)`, with the proof that it
is `X.run params ins J`. `none` elsewhere, and for a kernel without a launch on its operands. -/
meta def Compile.hostLaunch? (r : Compile.Result) : TermElabM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let g := r.goal
  let R := g.R; let J := g.J
  let R' ← whnfR R
  let some tag := (if R'.isConstOf ``Float then some "64" else if R'.isConstOf ``Float32 then some "32" else none)
    | return none
  let some decl ← Term.getDeclName? | return none
  let some gs ← Compile.extents J | return none
  -- the text that `@[kernel_extern]` generates names the constant: never a private name
  let decl := privateToUserName decl
  let env ← getEnv
  let mut i := 1
  while env.contains (decl ++ Name.mkSimple s!"ofFnK_{i}") do i := i + 1
  let name := decl ++ Name.mkSimple s!"ofFnK_{i}"
  let type ← inferType r.kernel
  -- exported with their bodies, as `@[kernel_extern]` needs, whatever the visibility of the declaration
  withExporting do
    addAndCompile (Declaration.defnDecl (mkDefinitionValEx name [] type r.kernel (.regular 0) .safe [name]))
    -- the checks of the handler reduce the kernel (its plan, its test): their cost grows with the kernel. Only the
    -- code of the scalar of the call is compiled.
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
      Host.Attr.addKernelExtern name { only := some tag }
  let launchName := name ++ Name.mkSimple s!"launch{tag}"
  let X := mkConst name
  unless (← getEnv).contains launchName do
    -- no launch on the operands (a buffer of integers): the compiled code through `runHost`/`runArrHost`
    let code := mkConst (name ++ Name.mkSimple s!"host{tag}")
    let pre := g.scalarArgs; let post := g.indexArgs
    unless g.X.isAppOf ``SmallTensor do
      let result := mkAppN (mkConst ``ElemKernel.runHost) (pre ++ #[X, code, r.params, r.ins] ++ post)
      let resultEq := mkAppN (mkConst ``ElemKernel.Lemmas.runHost_eq)
        (pre ++ #[g.instKernelOps, X, code, r.params, r.ins] ++ post)
      return some (X, result, resultEq)
    let xa := g.X.getAppArgs
    let result := mkAppN (mkConst ``ElemKernel.runArrHost)
      (pre ++ #[xa[3]!, xa[4]!, X, code, r.params, r.ins] ++ post)
    let resultEq := mkAppN (mkConst ``ElemKernel.Lemmas.runArrHost_eq)
      (pre ++ #[g.instKernelOps, xa[3]!, xa[4]!, X, code, r.params, r.ins] ++ post)
    return some (X, result, resultEq)
  let odims ← mkAppM ``HTuple.toList #[g.sh]
  let small? := if g.X.isAppOf ``SmallTensor then some g.X.getAppArgs else none
  let outTy := match small? with
    | some xa => mkApp2 (mkConst ``Ty.arr) xa[3]! xa[4]!
    | none => mkConst ``Ty.real
  let m ← mkAppM ``HMul.hMul #[← mkAppM ``axesSize #[odims], ← mkAppM ``Ty.outWidth #[outTy]]
  let zero ← mkAppOptM ``Host.Compiled.zeroT #[R, none, none, none, none, m]
  let xs ← r.bufVals.mapM fun x => mkAppM ``flatT #[x]
  let launchArgs : Array (Option Lean.Expr) :=
    r.paramVals.map some ++ r.bufVals.map (fun _ => none) ++ xs.map some ++ gs.map some ++ #[some m, some zero]
  let L ← mkAppOptM launchName launchArgs
  let hL ← mkAppOptM (launchName.appendAfter "_eq") launchArgs
  let params := r.params; let ins := r.ins
  -- `zeroT` is `Tensor.ofFn fun _ => 0` by definition: the kernel of Lean checks the statement of `ofLaunch_eq`
  let rhs ← mkAppM ``Kernel.evalTensorAt #[← mkAppM ``ElemKernel.toKernel #[X], params, ins, odims, mkNatLit 0, zero]
  let hL := Compile.hint hL (← mkEq L rhs)
  match small? with
  | some xa =>
    -- small tensors: the flat output seen as `nJ` small tensors (`Compile.ofLaunchArr`)
    let result := mkAppN (mkConst ``Compile.ofLaunchArr) (#[g.R, g.Rs, g.Rt, g.instST, g.instFlat, g.instArr]
      ++ g.indexArgs ++ #[xa[3]!, xa[4]!, L])
    let resultEq := mkAppN (mkConst ``Compile.Lemmas.ofLaunchArr_eq)
      (g.scalarArgs ++ #[g.instKernelOps, xa[3]!, xa[4]!, X, params, ins] ++ g.indexArgs ++ #[L, hL])
    return some (X, result, resultEq)
  | none =>
    let result := mkAppN (mkConst ``Compile.ofLaunch) (#[g.R, g.Rs, g.instFlat, g.instArr] ++ g.indexArgs ++ #[L])
    let resultEq := mkAppN (mkConst ``Compile.Lemmas.ofLaunch_eq)
      (g.scalarArgs ++ #[g.instKernelOps, X, params, ins] ++ g.indexArgs ++ #[L, hL])
    return some (X, result, resultEq)

/-- **`compile_ofFn`** on the main goal `OfFnKernel R f`: the translation (`Compile.compileOfFn`), and the field
`result` with the launch of the compiled C (`hostLaunch?`) or the launch of the kernel (`KernelElem.run`). -/
meta def Compile.evalOfFn : TacticM Unit := do
  let goal ← getMainGoal
  let r ← Compile.compileOfFn goal
  match ← Compile.hostLaunch? r with
  | some (X, result, resultEq) =>
    goal.assign (mkAppN (mkConst ``OfFnKernel.mk) (r.goal.toArray ++ #[X, r.params, r.ins, r.evalAtEq, result,
      resultEq]))
  | none =>
    let g := r.goal
    -- `KernelElem.run` of the goal's instance
    let result := mkAppN (mkConst ``KernelElem.run) (#[g.X, g.R, g.Rs, g.Rt, g.instROps, g.instST, g.instFlat,
      g.instArr, g.Ks, g.K, g.nX, g.instFlatX, g.instArrX, g.instReprX, g.ke, g.instKernelOps, r.kernel, r.params,
      r.ins] ++ g.indexArgs)
    let resultEq ← mkEqRefl result
    goal.assign (mkAppN (mkConst ``OfFnKernel.mk) (r.goal.toArray ++ #[r.kernel, r.params, r.ins, r.evalAtEq, result,
      resultEq]))
  replaceMainGoal []

end NumLean.KernelLang
