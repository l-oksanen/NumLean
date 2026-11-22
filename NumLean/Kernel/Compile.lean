module

public import NumLean.Kernel.OfFn
public import NumLean.Kernel.Compile.Internal.Meta
public meta import NumLean.Kernel.Compile.Internal.Meta
public import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Host.FrontLemmas
public meta import NumLean.Kernel.Host.Attr

/-!
# The `compile_ofFn` tactic

`compile_ofFn` proves `OfFnKernel R f` (`Kernel/OfFn.lean`): it translates the body of `f : J → R` to the IR of a
per-element kernel, collects what the body captures as the parameters and the input buffers of the kernel, and
proves that the work item `j` of a launch over the axes of `J` computes `f j`. It is the default argument of
`Tensor.ofFnK`.

**What the body may use** (anything else is an error that names the term):

* `let x := v; b` with `v` a scalar: a local of the kernel. A `let` of another type is substituted;
* on scalars: `+ - * /`, unary `-`, `ROps.exp`, `log`, `sqrt`, `sin`, `cos`, `abs`, `min`, `max`, numeric
  literals, `if c then a else b` and `if h : c then a else b` (both branches are computed);
* reads `x[t]` of a captured tensor of scalars `x : Tensor R I` over any index type: a load at the flat position of
  `t`;
* on indices: the index of the work item, pairs `(a, b)` and their projections `.1`, `.2` (the components of the
  work item are its indices along the axes of the launch: no division), `Fin.val`, `Fin.succ`, `Fin.castSucc`,
  `⟨n, h⟩`, `if`;
* on natural numbers: `+ - * / %` (truncated subtraction), literals, `if`;
* conditions: `< ≤ =` on natural numbers and on `Fin n`, `< ≤` on scalars, `¬ ∧ ∨`;
* folds `Fin.foldl n (fun acc i => …) init` of scalars (loops, nested, with `let`s in their bodies), also behind
  definitions (`sum n f`), and the equations tagged `@[kernel_rewrite]`;
* small tensors of literal shapes (`SmallTensor R s`, `R^⟦3⟧`, `R^⟦2, 2⟧`), kept as their components: `⊞`,
  `const`, `+ - •`, unary `-`, `dot` (up to 16 components), `if`, components `x[k]` at literal indices, `let`s
  (one local `real[s]` of the kernel); `cross₃` and other definitions are unfolded;
* a subterm that does not mention the index of the work item, nor a `let` of the body, is **closed**: it is
  computed by the caller, once, and is a parameter of the kernel (a scalar or an integer);
* any other definition is unfolded.

The index type `J` of the launch is `Fin n` or a product of them (its axes are the axes of the launch). The
elements are scalars, or small tensors of a literal shape (`KernelElem`, a kernel of `real[s]`).

The user's definitions in the body are inlined first (`prepare`), so that their `let`s are shared by the kernel.

**Compiled code.** When the scalar is `Float32` or `Float64` and the term is part of a declaration `d`, the kernel
is declared as the constant `d.ofFnK_<i>` and compiled to C by `@[kernel_extern]` (`Kernel/Host/Attr.lean`); the
field `host` of the result is its compiled code, so `Tensor.ofFnK` runs the C. The kernel does not depend on the
values the body captures (they are its parameters and buffers), so one compiled kernel serves every call.

The translator is in `Kernel/Compile/Internal/Meta.lean`, its step lemmas in `Kernel/Compile/Internal/Rules.lean`.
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
  let R := r.args[0]!; let J := r.args[16]!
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
  let a := r.args
  unless (← getEnv).contains launchName do
    -- no launch on the operands (a buffer of integers): the compiled code through `runHost`/`runArrHost`
    let code := mkConst (name ++ Name.mkSimple s!"host{tag}")
    unless a[8]!.isAppOf ``SmallTensor do
      let pre := #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!]
      let post := #[a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!]
      let result := mkAppN (mkConst ``ElemKernel.runHost) (pre ++ #[X, code, r.params, r.ins] ++ post)
      let resultEq := mkAppN (mkConst ``ElemKernel.Lemmas.runHost_eq) (pre ++ #[a[7]!, X, code, r.params, r.ins] ++ post)
      return some (X, result, resultEq)
    let xa := a[8]!.getAppArgs
    let pre := #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!]
    let post := #[a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!]
    let result := mkAppN (mkConst ``ElemKernel.runArrHost)
      (pre ++ #[xa[3]!, xa[4]!, X, code, r.params, r.ins] ++ post)
    let resultEq := mkAppN (mkConst ``ElemKernel.Lemmas.runArrHost_eq)
      (pre ++ #[a[7]!, xa[3]!, xa[4]!, X, code, r.params, r.ins] ++ post)
    return some (X, result, resultEq)
  let sh := r.args[20]!
  let odims ← mkAppM ``HTuple.toList #[sh]
  let small? := if a[8]!.isAppOf ``SmallTensor then some a[8]!.getAppArgs else none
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
  let zeroF := zero
  let rhs ← mkAppM ``Kernel.evalTensorAt #[← mkAppM ``ElemKernel.toKernel #[X], params, ins, odims, mkNatLit 0, zeroF]
  let hL := Compile.hint hL (← mkEq L rhs)
  match small? with
  | some xa =>
    -- small tensors: the flat output seen as `nJ` small tensors (`Compile.ofLaunchArr`)
    let result := mkAppN (mkConst ``Compile.ofLaunchArr) (#[a[0]!, a[1]!, a[3]!, a[4]!, a[5]!, a[6]!]
      ++ a.extract 16 22 ++ #[xa[3]!, xa[4]!, L])
    let resultEq := mkAppN (mkConst ``Compile.Lemmas.ofLaunchArr_eq)
      (a.extract 0 8 ++ #[xa[3]!, xa[4]!, X, params, ins] ++ a.extract 16 22 ++ #[L, hL])
    return some (X, result, resultEq)
  | none =>
    let result := mkAppN (mkConst ``Compile.ofLaunch) #[a[0]!, a[1]!, a[5]!, a[6]!, a[16]!, a[17]!, a[18]!, a[19]!,
      a[20]!, a[21]!, L]
    let resultEq := mkAppN (mkConst ``Compile.Lemmas.ofLaunch_eq)
      (a.extract 0 8 ++ #[X, params, ins] ++ a.extract 16 22 ++ #[L, hL])
    return some (X, result, resultEq)

@[tactic compileOfFn] meta def evalCompileOfFn : Tactic := fun _ => do
  let goal ← getMainGoal
  let r ← Compile.compileOfFn goal
  match ← Compile.hostLaunch? r with
  | some (X, result, resultEq) =>
    goal.assign (mkAppN (mkConst ``OfFnKernel.mk) (r.args ++ #[X, r.params, r.ins, r.evalAtEq, result, resultEq]))
  | none =>
    let a := r.args
    -- `KernelElem.run` of the goal's instance
    let result := mkAppN (mkConst ``KernelElem.run) (#[a[8]!, a[0]!, a[1]!, a[3]!, a[2]!, a[4]!, a[5]!, a[6]!, a[9]!,
      a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[7]!, r.kernel, r.params, r.ins] ++ a.extract 16 22)
    let resultEq ← mkEqRefl result
    goal.assign (mkAppN (mkConst ``OfFnKernel.mk) (r.args ++ #[r.kernel, r.params, r.ins, r.evalAtEq, result,
      resultEq]))
  replaceMainGoal []

end NumLean.KernelLang
