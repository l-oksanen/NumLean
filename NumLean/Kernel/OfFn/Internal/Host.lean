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
public import NumLean.Kernel.Host.Jit.Annotation
public meta import NumLean.Kernel.Host.Jit.Annotation

/-!
# `compile_ofFn`: the launch of the compiled code, and the tactic

`Compile.evalOfFn` runs the translator (`Compile.compileOfFn`, `Internal/Meta.lean`) on the goal `OfFnKernel R f`
and fills its field `result`: at `Float32` and `Float64`, in a declaration, the launch of the C that
`@[kernel_extern]` compiles from the kernel (`Compile.hostLaunch?`); at a scalar that is a variable with a model
(`TensorKernelOps`), in a declaration, the typed launches of the host scalars, precompiled at the scalars of
`@[jit_precompile …]` and into the JIT at the others, chosen at run time by the certificate of the scalar
(`Compile.jitLaunch?`); elsewhere `KernelElem.run`.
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
  -- the instances of the goal are NumLean's: the compiled C computes IEEE arithmetic on the bytes of `Buffer`, so a
  -- goal at other instances of `ROps`, `ArrayType`, `HasDefaultFlatRepr` (an `ROps Float` whose `mul` adds) is
  -- refused here, with no compiled code
  unless ← Host.Attr.hostInstancesOKAt R g.instROps g.instArr g.instFlat do
    throwError "compile_ofFn: the instances `ROps`, `ArrayType`, `HasDefaultFlatRepr` of this `Tensor.ofFnK` at `{R}` are not NumLean's: the compiled code computes IEEE arithmetic on the bytes of the buffers, so it is not certified for them (`Host.Attr.hostInstancesOK`). Use `Tensor.ofFn`."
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
      -- the last argument is `team`, the number of threads: one
      let result := mkAppN (mkConst ``ElemKernel.runHost) (pre ++ #[X, code, r.params, r.ins] ++ post ++ #[mkNatLit 1])
      let resultEq := mkAppN (mkConst ``ElemKernel.Lemmas.runHost_eq)
        (pre ++ #[g.instKernelOps, X, code, r.params, r.ins] ++ post ++ #[mkNatLit 1])
      return some (X, result, resultEq)
    let xa := g.X.getAppArgs
    let result := mkAppN (mkConst ``ElemKernel.runArrHost)
      (pre ++ #[xa[3]!, xa[4]!, X, code, r.params, r.ins] ++ post ++ #[mkNatLit 1])
    let resultEq := mkAppN (mkConst ``ElemKernel.Lemmas.runArrHost_eq)
      (pre ++ #[g.instKernelOps, xa[3]!, xa[4]!, X, code, r.params, r.ins] ++ post ++ #[mkNatLit 1])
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

/-- The `n` of a type `Tensor _ (Fin n)`. -/
meta def Compile.finSize (ty : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← whnfR ty
  let I ← whnfR ty.getAppArgs[1]!
  unless I.isAppOfArity ``Fin 1 do throwError "compile_ofFn: not a tensor over `Fin n`:{indentExpr ty}"
  return I.appArg!

/-- **At a scalar that is a variable**, in a declaration, for a closed kernel of real outputs, with an instance of
`TensorKernelOps` of the scalar (every model has one): the kernel declared as a constant `X` and compiled by
`@[kernel_extern]` at `Float32` and `Float64`, with the C at the scalars of the annotation `@[jit_precompile …]` of
the declaration and typed launches into the JIT at the others (`jit`). The result is a definition of its own,
`decl.jitOfFn_<i>`: logically `KernelElem.run` of the kernel through the goal's `KernelOps` (as without this), its
compiled code (`implemented_by`, `Host.Jit.Annotation.addImplementedBy`) the launch on the operands of the
precision of the scalar, `X.launch64` or `X.launch32` with the operands cast, chosen by the certificate of the
scalar (`TensorKernelOps.hostScalar`, `HostScalar.select`); `KernelElem.run` without a certificate. What the casts
assume is the certificate's assumption (`Storage/HostScalar.lean`). **A function that mentions a natural number `d`**
that the annotation names (`@[jit_precompile Float64 (d := 2, 3)]`): the site translated again at each value, the
literal in the place of `d` (`compile_ofFn` makes `d` a parameter of the launch; with the literal the kernel has
loops of known length), a constant per value compiled at the scalars of the annotation; the generic kernel with
typed launches into the JIT at every scalar. The compiled code compares `d` with the values (`cond (d == v) …`).
`none` otherwise. -/
meta def Compile.jitLaunch? (r : Compile.Result) (goalTy : Lean.Expr) : TermElabM (Option Lean.Expr) := do
  let g := r.goal
  let R ← whnfR g.R
  unless R.isFVar do return none
  if g.X.isAppOf ``SmallTensor then return none
  let some decl ← Term.getDeclName? | return none
  if r.kernel.hasFVar || r.kernel.hasMVar then
    Host.Jit.lint "`Tensor.ofFnK` (a kernel that depends on a variable)"
    return none
  let some _ ← Compile.extents g.J | return none
  let tkTy ← mkAppOptM ``TensorKernelOps #[g.Rs, g.R, g.instROps, g.instArr, g.instFlat]
  let some instTK ← synthInstance? tkTy | return none
  let tags ← Host.Jit.scalarTags
  -- the site at the values of a dimension of the annotation (the first natural number of the context that the
  -- function mentions and that the annotation names): the site translated again with the literal in its place
  let goalTy ← instantiateMVars goalTy
  let (dimVar, dimCases) : Option Lean.Expr × List (Nat × Compile.Result) ← do
    let mut found : Option Lean.Expr × List (Nat × Compile.Result) := (none, [])
    for ldecl in ← getLCtx do
      if found.2.isEmpty && !ldecl.isImplementationDetail && g.f.containsFVar ldecl.fvarId then
        if ← isDefEq ldecl.type (mkConst ``Nat) then
          let mut cs := []
          for v in ← Host.Jit.dimValues ldecl.userName do
            let mv ← mkFreshExprMVar (goalTy.replaceFVar ldecl.toExpr (mkNatLit v))
            try
              let rv ← Compile.compileOfFn mv.mvarId!
              if !rv.kernel.hasFVar && !rv.kernel.hasMVar then cs := cs ++ [(v, rv)]
            catch _ => pure ()
          if !cs.isEmpty then found := (some ldecl.toExpr, cs)
    pure found
  if tags.isEmpty then Host.Jit.lint "`Tensor.ofFnK`"
  let decl := privateToUserName decl
  -- the kernel `k` declared as a constant `decl.ofFnK_<i>` and compiled: the C at the scalars `pre`, typed launches
  -- into the JIT at the others
  let declare (k : Lean.Expr) (pre : List String) : TermElabM (Option Name) := do
    let env ← getEnv
    let mut i := 1
    while env.contains (decl ++ Name.mkSimple s!"ofFnK_{i}") do i := i + 1
    let name := decl ++ Name.mkSimple s!"ofFnK_{i}"
    let type ← inferType k
    withExporting do
      addAndCompile (Declaration.defnDecl (mkDefinitionValEx name [] type k (.regular 0) .safe [name]))
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
        Host.Attr.addKernelExtern name { jit := ["32", "64"].filter (!pre.contains ·) }
    let env ← getEnv
    unless env.contains (name ++ `launch64) && env.contains (name ++ `launch32) do return none
    return some name
  let ofLaunch (L : Lean.Expr) : Lean.Expr :=
    mkAppN (mkConst ``Compile.ofLaunch) (#[g.R, g.Rs, g.instFlat, g.instArr] ++ g.indexArgs ++ #[L])
  let odims ← mkAppM ``HTuple.toList #[g.sh]
  let m ← mkAppM ``HMul.hMul #[← mkAppM ``axesSize #[odims], ← mkAppM ``Ty.outWidth #[mkConst ``Ty.real]]
  let tR ← inferType (← mkAppOptM ``Host.Compiled.zeroT #[g.R, none, none, none, none, m])
  -- the launch of the constant `name` (translated as `rr`) on the operands at the precision of `F`, the operands cast
  let typed (rr : Compile.Result) (name : Name) (tag : String) (F : Lean.Expr) : TermElabM Lean.Expr := do
    let some gsr ← Compile.extents rr.goal.J | throwError "jit: the extents of a specialised site"
    let odr ← mkAppM ``HTuple.toList #[rr.goal.sh]
    let mr ← mkAppM ``HMul.hMul #[← mkAppM ``axesSize #[odr], ← mkAppM ``Ty.outWidth #[mkConst ``Ty.real]]
    let pvs ← rr.paramVals.mapM fun pv => do
      if ← isDefEq (← inferType pv) g.R then Host.Jit.castTo F pv else pure pv
    let xs ← rr.bufVals.mapM fun x => do
      let fx ← mkAppM ``flatT #[x]
      let n ← Compile.finSize (← inferType fx)
      Host.Jit.castTo (← inferType (← mkAppOptM ``Host.Compiled.zeroT #[F, none, none, none, none, n])) fx
    let zeroF ← mkAppOptM ``Host.Compiled.zeroT #[F, none, none, none, none, mr]
    let args : Array (Option Lean.Expr) :=
      pvs.map some ++ rr.bufVals.map (fun _ => none) ++ xs.map some ++ gsr.map some ++ #[some mr, some zeroF]
    let L ← mkAppOptM (name ++ Name.mkSimple s!"launch{tag}") args
    return ofLaunch (← Host.Jit.castTo tR L)
  let logicV := mkAppN (mkConst ``KernelElem.run) (#[g.X, g.R, g.Rs, g.Rt, g.instROps, g.instST, g.instFlat,
    g.instArr, g.Ks, g.K, g.nX, g.instFlatX, g.instArrX, g.instReprX, g.ke, g.instKernelOps, r.kernel, r.params,
    r.ins] ++ g.indexArgs)
  let thunk (e : Lean.Expr) : Lean.Expr := mkLambda `u .default (mkConst ``Unit) e
  let hs ← mkAppOptM ``TensorKernelOps.hostScalar #[g.Rs, g.R, g.instROps, g.instArr, g.instFlat, instTK]
  -- the launch of the constant `name` at the precision of the certificate, `KernelElem.run` without one
  let selectOf (rr : Compile.Result) (name : Name) : TermElabM Lean.Expr := do
    mkAppM ``HostScalar.select #[hs, thunk logicV, thunk (← typed rr name "32" (mkConst ``Float32)),
      thunk (← typed rr name "64" (mkConst ``Float))]
  let implV ← match dimVar with
    | none =>
      let some name ← declare r.kernel tags | return none
      selectOf r name
    | some dv => do
      -- `cond (d == v₁) (the site at v₁) (… (the generic site))`: at the values of the annotation their kernels,
      -- precompiled at its scalars; at the other values the generic kernel, by the JIT at every scalar
      let some gen ← declare r.kernel [] | return none
      let mut e ← selectOf r gen
      for (v, rv) in dimCases.reverse do
        let some name ← declare rv.kernel tags | return none
        let c ← mkAppM ``BEq.beq #[dv, mkNatLit v]
        e ← mkAppOptM ``cond #[← inferType logicV, c, ← selectOf rv name, e]
      pure e
  let env ← getEnv
  let mut j := 1
  while env.contains (decl ++ Name.mkSimple s!"jitOfFn_{j}") do j := j + 1
  Host.Jit.addImplementedBy (decl ++ Name.mkSimple s!"jitOfFn_{j}") logicV implV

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
  match ← Compile.jitLaunch? r (← goal.getType) with
  | some result =>
    goal.assign (mkAppN (mkConst ``OfFnKernel.mk) (r.goal.toArray ++ #[r.kernel, r.params, r.ins, r.evalAtEq, result,
      ← mkEqRefl result]))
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
