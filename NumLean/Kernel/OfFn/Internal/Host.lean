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
public meta import NumLean.Kernel.Run.JitUnfold

/-!
# `compile_ofFn`: the launch of the compiled code, and the tactic

`Compile.evalOfFn` runs the translator (`Compile.compileOfFn`, `Internal/Meta.lean`) on the goal `OfFnKernel R f`
and fills its field `result`: at `Float32` and `Float64`, in a declaration, the launch of the C that
`@[kernel_extern]` compiles from the kernel (`Compile.hostLaunch?`); at a scalar that is a variable with a model
(`TensorKernelOps`), in a declaration, the typed launches of the host scalars into the JIT, chosen at run time by the
certificate of the scalar (`Compile.jitLaunch?`); elsewhere `KernelElem.run`. `@[jit_precompile …]` on the declaration compiles
the kernel with the module, as for every launch (`NumLean/Kernel/Host/Jit/Precompile.lean`): the launch finds it by its text.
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

/-- `unsafeCast e : T`. -/
meta def Compile.unsafeCastTo (T e : Lean.Expr) : MetaM Lean.Expr := mkAppOptM ``unsafeCast #[none, T, e]

/-- **The definitions `logic` (safe, with `implemented_by logic.impl`) and `logic.impl` (unsafe)** of the values
`logicV` and `implV` over the free variables they mention, and the application of `logic` to them. With `nospecialize`
both are `@[nospecialize]`, so a caller at a concrete scalar calls them as they are (`Tests/Kernel/OfFn/ScalarCapture.lean`). -/
meta def Compile.addImplementedBy (logic : Name) (logicV implV : Lean.Expr) (nospecialize : Bool) : MetaM Lean.Expr := do
  let ty ← inferType logicV
  let pair ← mkAppOptM ``PProd.mk #[ty, ty, logicV, implV]
  let pairTy ← mkAppM ``PProd #[ty, ty]
  let r ← Closure.mkValueTypeClosure pairTy pair (zetaDelta := true)
  let (lv, iv, t) ← lambdaTelescope r.value fun xs v => do
    let args := v.getAppArgs
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    pure (← mkLambdaFVars xs a, ← mkLambdaFVars xs b, ← mkForallFVars xs (← inferType a))
  let implN := logic ++ `impl
  let implVal : DefinitionVal :=
    { name := implN, levelParams := r.levelParams.toList, type := t, value := iv
      hints := ReducibilityHints.«opaque», safety := DefinitionSafety.«unsafe» }
  withExporting do
    addDecl (Declaration.defnDecl implVal)
    if nospecialize then Lean.Compiler.nospecializeAttr.setTag implN
    compileDecls #[implN]
    let logicVal : DefinitionVal :=
      { name := logic, levelParams := r.levelParams.toList, type := t, value := lv
        hints := .regular 0, safety := .safe }
    addDecl (Declaration.defnDecl logicVal)
    if nospecialize then Lean.Compiler.nospecializeAttr.setTag logic
    match Compiler.implementedByAttr.setParam (← getEnv) logic implN with
    | .ok env => setEnv env
    | .error msg => throwError "compile_ofFn: {msg}"
    compileDecls #[logic]
  return mkAppN (Lean.mkConst logic (r.levelArgs.toList)) r.exprArgs

/-- **At a scalar that is a variable**, in a declaration, for a closed kernel of real outputs, with an instance of
`HasHostScalar` of the scalar (every model has one): the kernel declared as a constant `X`, with typed launches into the JIT
at `Float32` and `Float64` (`@[kernel_extern]`, `jit`). The result is a definition of its own,
`decl.jitOfFn_<i>`: logically `KernelElem.run` of the kernel through the goal's `KernelOps` (as without this), its
compiled code (`implemented_by`, `Compile.addImplementedBy`) the launch on the operands of the
precision of the scalar, `X.launch64` or `X.launch32` with the operands cast, chosen by the certificate of the
scalar (`HasHostScalar.hostScalar`, `HostScalar.select`); `KernelElem.run` without a certificate. What the casts
assume is the certificate's assumption (`Storage/HostScalar.lean`). The definition is looked through (`@[jit_unfold]`), so that
the attributes of the declaration see the launch. `none` otherwise. -/
meta def Compile.jitLaunch? (r : Compile.Result) : TermElabM (Option Lean.Expr) := do
  let g := r.goal
  let R ← whnfR g.R
  unless R.isFVar do return none
  if g.X.isAppOf ``SmallTensor then return none
  let some decl ← Term.getDeclName? | return none
  if r.kernel.hasFVar || r.kernel.hasMVar then return none
  let some gs ← Compile.extents g.J | return none
  let hhTy ← mkAppOptM ``HasHostScalar #[g.R, g.Rs, g.instROps, g.instArr, g.instFlat]
  let some instHH ← synthInstance? hhTy | return none
  let decl := privateToUserName decl
  let env ← getEnv
  let mut i := 1
  while env.contains (decl ++ Name.mkSimple s!"ofFnK_{i}") do i := i + 1
  let name := decl ++ Name.mkSimple s!"ofFnK_{i}"
  let type ← inferType r.kernel
  withExporting do
    addAndCompile (Declaration.defnDecl (mkDefinitionValEx name [] type r.kernel (.regular 0) .safe [name]))
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
      Host.Attr.addKernelExtern name { jit := ["32", "64"] }
  unless (← getEnv).contains (name ++ `launch64) && (← getEnv).contains (name ++ `launch32) do return none
  let ofLaunch (L : Lean.Expr) : Lean.Expr :=
    mkAppN (mkConst ``Compile.ofLaunch) (#[g.R, g.Rs, g.instFlat, g.instArr] ++ g.indexArgs ++ #[L])
  let odims ← mkAppM ``HTuple.toList #[g.sh]
  let m ← mkAppM ``HMul.hMul #[← mkAppM ``axesSize #[odims], ← mkAppM ``Ty.outWidth #[mkConst ``Ty.real]]
  let tR ← inferType (← mkAppOptM ``Host.Compiled.zeroT #[g.R, none, none, none, none, m])
  -- the launch of the constant `name` on the operands at the precision of `F`, the operands cast
  let typed (tag : String) (F : Lean.Expr) : TermElabM Lean.Expr := do
    let pvs ← r.paramVals.mapM fun pv => do
      if ← isDefEq (← inferType pv) g.R then Compile.unsafeCastTo F pv else pure pv
    let xs ← r.bufVals.mapM fun x => do
      let fx ← mkAppM ``flatT #[x]
      let n ← Compile.finSize (← inferType fx)
      Compile.unsafeCastTo (← inferType (← mkAppOptM ``Host.Compiled.zeroT #[F, none, none, none, none, n])) fx
    let zeroF ← mkAppOptM ``Host.Compiled.zeroT #[F, none, none, none, none, m]
    let args : Array (Option Lean.Expr) :=
      pvs.map some ++ r.bufVals.map (fun _ => none) ++ xs.map some ++ gs.map some ++ #[some m, some zeroF]
    let L ← mkAppOptM (name ++ Name.mkSimple s!"launch{tag}") args
    return ofLaunch (← Compile.unsafeCastTo tR L)
  let logicV := mkAppN (mkConst ``KernelElem.run) (#[g.X, g.R, g.Rs, g.Rt, g.instROps, g.instST, g.instFlat,
    g.instArr, g.Ks, g.K, g.nX, g.instFlatX, g.instArrX, g.instReprX, g.ke, g.instKernelOps, r.kernel, r.params,
    r.ins] ++ g.indexArgs)
  let thunk (e : Lean.Expr) : Lean.Expr := mkLambda `u .default (mkConst ``Unit) e
  let hs ← mkAppOptM ``HasHostScalar.hostScalar #[g.R, g.Rs, g.instROps, g.instArr, g.instFlat, instHH]
  -- the launch at the precision of the certificate, `KernelElem.run` without one
  let implV ← mkAppM ``HostScalar.select #[hs, thunk logicV, thunk (← typed "32" (mkConst ``Float32)),
    thunk (← typed "64" (mkConst ``Float))]
  let env ← getEnv
  let mut j := 1
  while env.contains (decl ++ Name.mkSimple s!"jitOfFn_{j}") do j := j + 1
  let site := decl ++ Name.mkSimple s!"jitOfFn_{j}"
  -- a parameter of the scalar is cast to the float (`unsafeCastTo`); in a specialization at `R := Float32` that is a cast
  -- between a `float32` and an object, which the IR check refuses (`lny-ofFnK-scalar-capture`): such a site is not
  -- specialized. A site without one keeps its specialization, which calls the typed launch directly.
  let castsScalar ← r.paramVals.anyM fun pv => do isDefEq (← inferType pv) g.R
  let result ← Compile.addImplementedBy site logicV implV castsScalar
  modifyEnv fun env => JitUnfold.unfoldExt.addEntry env site
  return some result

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
  match ← Compile.jitLaunch? r with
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
