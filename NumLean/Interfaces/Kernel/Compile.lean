module

public import NumLean.Interfaces.Kernel.CompileMeta
public import NumLean.Interfaces.Kernel.ComplexExpr
public import NumLean.Interfaces.Kernel.Expr
public import NumLean.Interfaces.Kernel.Register

/-!
# The `compile_kernel` tactic and its rules

One `@[compile_kernel]` theorem for `var` and for each of the 13 operation constructors of
`KernelExpr`. A rule says: if the subtrees evaluate to `x` and `y`, then the tree built from them
evaluates to the corresponding operation applied to `x` and `y`. Used with
`apply_rulesets [compile_kernel]` on a goal `?k.eval vars params = e`, they find the tree `?k` from
the term `e`.

There are no theorem rules for `lit` and `param`: their conclusion `(lit c).eval vars params = c`
would match every term, so they are rule procedures (meta rules that check the term).
In order of priority:
* `compileCollectParams` sets `params` (and `nparam`) on the root goal when they are metavariables
  (`collectKernelParams` of `Kernel/CompileMeta.lean`, shared with the complex rules of
  `Kernel/ComplexCompile.lean`);
* `compileLit` turns a numeric literal into `lit`;
* `compileParam` turns a term without the inputs that is among `params` into `param i`;
* the theorem rules;
* `compileUnsupported` reports the innermost subterm that no rule handled.

The theorem rules and `compileParam` are matched at `.reducible` transparency.

The tactic `compile_kernel` runs the ruleset; it is meant as a default argument,
`(h : IsKernel₁ k params f := by compile_kernel)`.

**Callers need a `meta` import.** A rule procedure defined here runs in a module only if that
module meta-imports this one, directly or through a `public meta import` of a module it imports.
`NumLean.Interfaces.Kernel` (and so `NumLean`) has `public meta import` of this module, so callers
import `NumLean.Interfaces.Kernel` or `NumLean`, not this module alone. Otherwise the tactic fails
with "Invalid `meta` definition …, `compileLit` is not accessible here".
-/

@[expose] public section

namespace NumLean.KernelExpr

variable {K : Type} [ROps K] {nvar nparam : Nat} {vars : Fin nvar → K} {params : Fin nparam → K}

@[compile_kernel]
theorem compile_var (i : Fin nvar) :
    (var i : KernelExpr K nvar nparam).eval vars params = vars i := rfl

@[compile_kernel]
theorem compile_add {a b : KernelExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.add b).eval vars params = x + y := by
  rw [eval_add, ha, hb]

@[compile_kernel]
theorem compile_sub {a b : KernelExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.sub b).eval vars params = x - y := by
  rw [eval_sub, ha, hb]

@[compile_kernel]
theorem compile_mul {a b : KernelExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.mul b).eval vars params = x * y := by
  rw [eval_mul, ha, hb]

@[compile_kernel]
theorem compile_div {a b : KernelExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.div b).eval vars params = x / y := by
  rw [eval_div, ha, hb]

@[compile_kernel]
theorem compile_neg {a : KernelExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.neg.eval vars params = -x := by
  rw [eval_neg, ha]

@[compile_kernel]
theorem compile_abs {a : KernelExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.abs.eval vars params = ROps.abs x := by
  rw [eval_abs, ha]

@[compile_kernel]
theorem compile_sqrt {a : KernelExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.sqrt.eval vars params = ROps.sqrt x := by
  rw [eval_sqrt, ha]

@[compile_kernel]
theorem compile_exp {a : KernelExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.exp.eval vars params = ROps.exp x := by
  rw [eval_exp, ha]

@[compile_kernel]
theorem compile_log {a : KernelExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.log.eval vars params = ROps.log x := by
  rw [eval_log, ha]

@[compile_kernel]
theorem compile_sin {a : KernelExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.sin.eval vars params = ROps.sin x := by
  rw [eval_sin, ha]

@[compile_kernel]
theorem compile_cos {a : KernelExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.cos.eval vars params = ROps.cos x := by
  rw [eval_cos, ha]

@[compile_kernel]
theorem compile_min {a b : KernelExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.min b).eval vars params = ROps.min x y := by
  rw [eval_min, ha, hb]

@[compile_kernel]
theorem compile_max {a b : KernelExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.max b).eval vars params = ROps.max x y := by
  rw [eval_max, ha, hb]

meta section

open Lean Meta in
/-- The collection rule: on the root goal, while `params` is still a metavariable, sets `params` to
`![t₀, …, tₙ₋₁]`, the parameters of the term, and `nparam` to their count
(`collectKernelParams`). It never proves the goal (it returns `none`), so the other rules run next;
it runs first. -/
@[compile_kernel (high + 2)]
ruleproc compileCollectParams , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : KernelExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ _ => do
    collectKernelParams #[K] #[nparam] #[params] #[""] vars e 0
    return none

open Lean Meta in
/-- The parameter rule: a term `e` that does not contain the inputs and is not a literal is the
parameter `param i`, where `params` is `![…]` with `e` at index `i` (compared syntactically).
The proof is `Eq.refl`: `(param i).eval vars params` reduces to `params i`, which is `e`. If `e` is
not among the parameters it returns `none`, so the theorem rules (or the error) handle it. -/
@[compile_kernel (default + 1)]
ruleproc compileParam , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : KernelExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ goal =>
    kernelParam? nparam params vars k e goal fun idx =>
      mkApp4 (mkConst ``KernelExpr.param) K nvar nparam idx

open Lean Meta in
/-- The literal rule: if `e` is a numeric literal (`isKernelLiteral`), the tree is `lit e`, by
`eval_lit`. It runs before the theorem rules, so that `-2.5` becomes one literal and not
`neg (lit 2.5)`. -/
@[compile_kernel high]
ruleproc compileLit , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : KernelExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ _ =>
    kernelLit? e k (mkApp4 (mkConst ``KernelExpr.lit) K nvar nparam) fun e =>
      mkAppOptM ``KernelExpr.eval_lit #[K, none, nvar, nparam, vars, params, e]

open Lean Meta in
/-- The error rule: no other rule handled the term `e`, so `compile_kernel` fails and names it.
`apply_rulesets` does not catch exceptions, and the theorem rules handle a term before its
subterms, so the error names the innermost subterm that is not supported. When the tree `k` is
given rather than searched for, the error also says that the term may only differ from it. -/
@[compile_kernel 0]
ruleproc compileUnsupported , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : KernelExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ _ =>
    throwKernelUnsupported "" "the input variables, numeric literals, captured scalars \
      (parameters), `+`, `-`, `*`, `/`, unary `-`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, \
      `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min` and `ROps.max`." vars k e #[params]

end

end NumLean.KernelExpr

namespace NumLean

/-- Where the parameter data sit among the arguments of a `compile_kernel` goal: the number of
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
`compile_kernel` goal: `IsKernel k params f` (`IsKernel₁`, `IsKernel₂`), one vector, or
`IsComplexKernel k rparams cparams f` (`IsComplexKernel₁`, `IsComplexKernel₂`, `IsRealKernel`,
`IsRealKernel₁`), a real and a complex vector; `none` for any other goal. -/
meta def compileKernelGoalArgs? (goalType : Expr) : Option CompileKernelGoalArgs :=
  match goalType.getAppFn.constName? with
  -- `@IsKernel K _ nvar nparam k params f`
  | some ``IsKernel => some { nargs := 7, tree := 4, vectors := #[(3, 5, 0, 2)] }
  -- `@IsKernel₁ K _ nparam k params f`
  | some ``IsKernel₁ | some ``IsKernel₂ =>
    some { nargs := 6, tree := 3, vectors := #[(2, 4, 0, 2)] }
  -- `@IsComplexKernel R K _ _ nvar nrparam ncparam k rparams cparams f`
  | some ``IsComplexKernel | some ``IsRealKernel =>
    some { nargs := 11, tree := 7, vectors := #[(5, 8, 0, 3), (6, 9, 1, 4)] }
  -- `@IsComplexKernel₁ R K _ _ nrparam ncparam k rparams cparams f`
  | some ``IsComplexKernel₁ | some ``IsComplexKernel₂ | some ``IsRealKernel₁ =>
    some { nargs := 10, tree := 6, vectors := #[(4, 7, 0, 3), (5, 8, 1, 4)] }
  | _ => none

open Lean Meta Elab Tactic in
/-- Runs the `compile_kernel` ruleset on the main goal.

The goal is `IsKernel k params f` (or `IsKernel₁`, `IsKernel₂`), or one of the complex predicates
`IsComplexKernel k rparams cparams f` (`IsComplexKernel₁`, `IsComplexKernel₂`, `IsRealKernel`,
`IsRealKernel₁`), where the counts (`nparam`, or `nrparam` and `ncparam`), `k` and the parameter
vectors are usually metavariables of the default argument's application. When the application sits
under a binder that the elaborator closed before running the tactic (a `fun c =>`, a `do` loop, a
`have`), these metavariables have been replaced by applied ones, `?k' c`, and the rules cannot
assign them: `?k' c =?= KernelExpr.var ?i` fails because `?i` lives in the goal's context, which has
`c`. So the search runs on fresh metavariables created in the goal's local context, for each count,
the tree and each vector that is a metavariable or an applied one (the positions come from
`compileKernelGoalArgs?`; the fresh tree's type has the fresh counts); the original ones are then
unified with the closed results (`?k' c =?= var 0` is a pattern), and the goal is assigned with its
own type as a hint (`mkExpectedTypeHint`). Any other goal is passed to the ruleset as it is. -/
meta def evalCompileKernel : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let goalType ← instantiateMVars (← goal.getType)
  let search : TacticM Unit := evalTactic (← `(tactic|
    apply_rulesets (maxDepth := 1000) (assumption := false) [$(mkIdent `compile_kernel):ident]))
  let some shape := compileKernelGoalArgs? goalType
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
    throwError "compile_kernel: cannot assign the kernel{indentExpr (← instantiateMVars k')}
      with the parameters{paramsMsg}
to the goal{indentExpr goalType}"
  let proof ← instantiateMVars newGoal
  let proof := if proof.isAppOfArity ``id 2 then proof.appArg! else proof
  goal.assign (← mkExpectedTypeHint proof (← instantiateMVars goalType))
  setGoals []

/-- Proves `IsKernel k params f` (or `IsKernel₁`, `IsKernel₂`) by the `compile_kernel` ruleset,
finding the tree `k` when it is a metavariable. Meant as a default argument,
`(h : IsKernel₁ k params f := by compile_kernel)`.

The rules of `ai/notes/kernel_map_plan.md` apply:
1. the body of `f` may use the input variables, numeric literals (`OfNat`, `OfScientific`, and their
   negation, each one `lit`), `+`, `-`, `*`, `/`, unary `-`, and `ROps.abs`, `sqrt`, `exp`, `log`,
   `sin`, `cos`, `min`, `max`, each giving the constructor of that operation;
2. the tree is indexed by the arity, so it is well formed by construction;
3. captured scalars become parameters: when `params` is a metavariable, it is set to
   `![t₀, …, tₙ₋₁]`, the maximal subterms without the inputs that are not literals, deduplicated, in
   order of first occurrence, and `nparam` to their count; each `tᵢ` compiles to `param i`;
4. the rules are structural, one per operation, so the proof holds at `Float64` by unfolding; on any
   other term the tactic fails with `compile_kernel: unsupported term` and the innermost
   unsupported subterm.

It works under binders introduced inside the term: `fun c => x.map fun v => v * c`, the body of a
`do` loop, the bodies of `have` and `let`, an applied `fun s => …`. A captured variable bound there
is one parameter (`![c]`, `![s]`, tree `div (var 0) (param 0)` for `fun v => v / s`); the proof has
the goal's type `IsKernel₁ k params f` (not the unfolded `∀ vars, …`). One exception in the
*elaborated term*: a `let`-bound scalar `let s := t + t` is compiled as `param 0` with `s` in the
search, but the elaborator writes the parameter vector with the value, `![t + t]` (the implicit
arguments `k` and `params` live outside the `let` when the tactic runs, so the unifier substitutes
the value); `have s := t + t` keeps `![s]`.

It proves the complex predicates `IsComplexKernel₁ k rparams cparams f` (`IsComplexKernel`,
`IsComplexKernel₂`, `IsRealKernel`, `IsRealKernel₁`) the same way, with the rules of
`Kernel/ComplexCompile.lean`, under the same binders; a captured scalar goes to `rparams` or
`cparams` by its type.

It runs with `maxDepth := 1000` (the default 50 would cap the nesting depth of `f`) and without
closing goals by local hypotheses. The caller's module must import `NumLean.Interfaces.Kernel` or
`NumLean`, which meta-import the rule procedures. -/
elab "compile_kernel" : tactic => evalCompileKernel

end NumLean
