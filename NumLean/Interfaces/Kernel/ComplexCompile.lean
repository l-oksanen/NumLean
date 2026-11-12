module

public import NumLean.Interfaces.Kernel.ComplexExpr
public import NumLean.Interfaces.Kernel.Register
public import NumLean.Interfaces.Kernel.Compile

/-!
# `compile_kernel` rules for complex kernels

The rules of the `compile_kernel` ruleset (`Kernel/Compile.lean`) for the two-sorted complex kernel
expression `ComplexKernelExpr`/`RealKernelExpr` (`Kernel/ComplexExpr.lean`). With them,
`compile_kernel` proves `IsComplexKernel₁ k rparams cparams f`, `IsComplexKernel₂ …` and
`IsRealKernel₁ …` goals and finds the tree `k` when it is a metavariable.

As for `KernelExpr`, they are structural (rule 4 of `ai/notes/kernel_map_plan.md`):
* one `@[compile_kernel]` theorem per constructor: for the complex sort `var`, `add`, `sub`, `mul`,
  `div`, `neg`, `conj` (`star`) and the crossing `make` (`RCOps.make`, two real subtrees); for the
  real sort the `ROps` operations `add` … `max` and the crossings `re`, `im`, `cabs`
  (`RCOps.re/im/cabs`, one complex subtree each);
* a collection rule per sort (priority `high + 2`): on the root goal, the captured scalars of either
  sort become parameters. While `rparams` or `cparams` is a metavariable, it is set to `![t₀, …]`,
  the maximal subterms of its type (`R` or `K`) that do not contain the inputs and are not literals,
  deduplicated, in order of first occurrence (`KernelExpr.collectParamsOfTypes`), and `nrparam` or
  `ncparam` to their count;
* a literal rule per sort (priority `high`): a numeric literal (`KernelExpr.isKernelLiteral`) is
  `lit` of the goal's sort, so `(2 : Complex64)` is a complex `lit` and `(0.5 : Float64)` a real
  `lit`;
* a parameter rule per sort (priority `default + 1`): a term without the inputs that is among the
  sort's parameters is `param i`;
* an unsupported-term rule per sort (priority `0`), which names the innermost subterm no other rule
  handled.

The goal's sort is the type of the tree, so a rule of one sort never applies to a goal of the other
(the conclusions have different `eval` heads). The theorem rules are matched at `.reducible`
transparency, the parameters are compared syntactically.

The binder handling of `compile_kernel` (`evalCompileKernel`) covers only the `IsKernel` goals:
a complex kernel's default argument must not sit under a binder that the elaborator closes before
running the tactic (a `fun c =>`, a `do` loop, a `have`).

Callers need the `meta` import of this module, which `NumLean.Interfaces.Kernel` provides (see
`Kernel/Compile.lean`).
-/

@[expose] public section

namespace NumLean

variable {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat} {vars : Fin nvar → K}
  {rparams : Fin nrparam → R} {cparams : Fin ncparam → K}

namespace ComplexKernelExpr

@[compile_kernel]
theorem compile_var (i : Fin nvar) :
    (var i : ComplexKernelExpr R K nvar nrparam ncparam).eval vars rparams cparams = vars i := rfl

@[compile_kernel]
theorem compile_add {a b : ComplexKernelExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.add b).eval vars rparams cparams = x + y := by
  rw [eval_add, ha, hb]

@[compile_kernel]
theorem compile_sub {a b : ComplexKernelExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.sub b).eval vars rparams cparams = x - y := by
  rw [eval_sub, ha, hb]

@[compile_kernel]
theorem compile_mul {a b : ComplexKernelExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.mul b).eval vars rparams cparams = x * y := by
  rw [eval_mul, ha, hb]

@[compile_kernel]
theorem compile_div {a b : ComplexKernelExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.div b).eval vars rparams cparams = x / y := by
  rw [eval_div, ha, hb]

@[compile_kernel]
theorem compile_neg {a : ComplexKernelExpr R K nvar nrparam ncparam} {x : K}
    (ha : a.eval vars rparams cparams = x) : a.neg.eval vars rparams cparams = -x := by
  rw [eval_neg, ha]

@[compile_kernel]
theorem compile_conj {a : ComplexKernelExpr R K nvar nrparam ncparam} {x : K}
    (ha : a.eval vars rparams cparams = x) : a.conj.eval vars rparams cparams = star x := by
  rw [eval_conj, ha]

@[compile_kernel]
theorem compile_make {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (make a b).eval vars rparams cparams = RCOps.make x y := by
  rw [eval_make, ha, hb]

end ComplexKernelExpr

namespace RealKernelExpr

@[compile_kernel]
theorem compile_add {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.add b).eval vars rparams cparams = x + y := by
  rw [eval_add, ha, hb]

@[compile_kernel]
theorem compile_sub {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.sub b).eval vars rparams cparams = x - y := by
  rw [eval_sub, ha, hb]

@[compile_kernel]
theorem compile_mul {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.mul b).eval vars rparams cparams = x * y := by
  rw [eval_mul, ha, hb]

@[compile_kernel]
theorem compile_div {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.div b).eval vars rparams cparams = x / y := by
  rw [eval_div, ha, hb]

@[compile_kernel]
theorem compile_neg {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.neg.eval vars rparams cparams = -x := by
  rw [eval_neg, ha]

@[compile_kernel]
theorem compile_abs {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.abs.eval vars rparams cparams = ROps.abs x := by
  rw [eval_abs, ha]

@[compile_kernel]
theorem compile_sqrt {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.sqrt.eval vars rparams cparams = ROps.sqrt x := by
  rw [eval_sqrt, ha]

@[compile_kernel]
theorem compile_exp {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.exp.eval vars rparams cparams = ROps.exp x := by
  rw [eval_exp, ha]

@[compile_kernel]
theorem compile_log {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.log.eval vars rparams cparams = ROps.log x := by
  rw [eval_log, ha]

@[compile_kernel]
theorem compile_sin {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.sin.eval vars rparams cparams = ROps.sin x := by
  rw [eval_sin, ha]

@[compile_kernel]
theorem compile_cos {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.cos.eval vars rparams cparams = ROps.cos x := by
  rw [eval_cos, ha]

@[compile_kernel]
theorem compile_min {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.min b).eval vars rparams cparams = ROps.min x y := by
  rw [eval_min, ha, hb]

@[compile_kernel]
theorem compile_max {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.max b).eval vars rparams cparams = ROps.max x y := by
  rw [eval_max, ha, hb]

@[compile_kernel]
theorem compile_re {a : ComplexKernelExpr R K nvar nrparam ncparam} {z : K}
    (ha : a.eval vars rparams cparams = z) :
    (RealKernelExpr.re a).eval vars rparams cparams = RCOps.re z := by
  rw [eval_re, ha]

@[compile_kernel]
theorem compile_im {a : ComplexKernelExpr R K nvar nrparam ncparam} {z : K}
    (ha : a.eval vars rparams cparams = z) :
    (RealKernelExpr.im a).eval vars rparams cparams = RCOps.im z := by
  rw [eval_im, ha]

@[compile_kernel]
theorem compile_cabs {a : ComplexKernelExpr R K nvar nrparam ncparam} {z : K}
    (ha : a.eval vars rparams cparams = z) :
    (RealKernelExpr.cabs a).eval vars rparams cparams = RCOps.cabs z := by
  rw [eval_cabs, ha]

end RealKernelExpr

meta section

open Lean Meta Qq

/-- The error of the unsupported-term rules `ComplexKernelExpr.compileUnsupported` and
`RealKernelExpr.compileUnsupported`: `compile_kernel` fails on the term `e` (of the sort `sort`),
the innermost subterm that no rule handled. `vars`, `k` and `params` are the goal's input vector,
tree and parameter vectors, as in `KernelExpr.compileUnsupported`. -/
def throwComplexKernelUnsupported {α : Type} (sort : String) (vars k e : Expr)
    (params : Array Expr) : MetaM α := do
  let e ← Core.betaReduce (← instantiateMVars e)
  let k ← instantiateMVars k
  let closed := match (← instantiateMVars vars) with
    | .fvar varsId => !e.containsFVar varsId && !e.hasLooseBVars
    | _ => false
  let params ← params.mapM instantiateMVars
  let reason ←
    if closed then
      pure m!"\nIt does not depend on the inputs and is not among the parameters\
        {indentD (MessageData.joinSep (params.toList.map fun p => m!"{p}") ", ")}"
    else if k.isMVar then pure m!""
    else pure m!"\nor it does not match the given tree{indentExpr k}"
  throwError "compile_kernel: unsupported {sort} term{indentExpr e}{reason}\n\
    Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, \
    `*`, `/`, unary `-`, `star`, `RCOps.make`, `RCOps.re`, `RCOps.im`, `RCOps.cabs`, \
    `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min` and \
    `ROps.max`."


/-- The collection step shared by `ComplexKernelExpr.compileCollectParams` and
`RealKernelExpr.compileCollectParams`, on a root goal `k.eval vars rparams cparams = e` whose term
`e` is of the real sort (`sortIdx = 0`) or the complex sort (`sortIdx = 1`). While `rparams` or
`cparams` is still a metavariable, it collects the parameters of `e` by type
(`KernelExpr.collectParamsOfTypes` with the types `#[R, K]`) and sets each free vector to
`![t₀, …, tₙ₋₁]` and its count to `n` (`KernelExpr.assignParamVector`): a real captured scalar
goes to `rparams`, a complex one to `cparams`, each in order of first occurrence. -/
def collectComplexKernelParams (R K nrparam ncparam vars rparams cparams e : Expr)
    (sortIdx : Nat) : MetaM Unit := do
  unless (← instantiateMVars rparams).isMVar || (← instantiateMVars cparams).isMVar do
    return
  let .fvar varsId ← instantiateMVars vars | return
  let e ← Core.betaReduce (← instantiateMVars e)
  let ps ← KernelExpr.collectParamsOfTypes #[R, K] varsId e sortIdx #[#[], #[]]
  KernelExpr.assignParamVector R nrparam rparams ps[0]! "real "
  KernelExpr.assignParamVector K ncparam cparams ps[1]! "complex "

/-- The parameter step shared by `ComplexKernelExpr.compileParam` and `RealKernelExpr.compileParam`:
a term `e` that does not contain the inputs and is not a literal is the parameter `param i` of the
goal's sort, where `params : Fin nparam → T` (the goal sort's vector) is `![…]` with `e` at index
`i` (compared syntactically). `mkParam idx` builds the tree `param idx`. The proof is `Eq.refl`
with the goal as type hint; `none` if `e` is not among the parameters. -/
def complexKernelParam? (nparam params vars k e goal : Expr) (mkParam : Expr → Expr) :
    MetaM (Option Expr) := do
  let .fvar varsId ← instantiateMVars vars | return none
  let e ← Core.betaReduce (← instantiateMVars e)
  if e.containsFVar varsId || e.hasLooseBVars || KernelExpr.isKernelLiteral e then
    return none
  let (entries, _, tail) ←
    Matrix.matchVecConsPrefix (nparam : Q(Nat)) (← instantiateMVars params)
  unless (← whnfR tail).isAppOf ``Matrix.vecEmpty do
    return none
  let some i := entries.idxOf? e | return none
  let nparam ← instantiateMVars nparam
  let idx ← mkNumeral (mkApp (mkConst ``Fin) nparam) i
  unless ← isDefEq k (mkParam idx) do
    return none
  let goal ← instantiateMVars goal
  let some (_, lhs, _) := goal.eq? | return none
  unless ← withDefault <| isDefEq lhs e do
    return none
  return some (← mkExpectedTypeHint (← mkEqRefl e) goal)

end

namespace ComplexKernelExpr

meta section

open Lean Meta

/-- The collection rule of the complex sort: on the root goal, while `rparams` or `cparams` is
still a metavariable, sets it to the captured scalars of its type (`collectComplexKernelParams`).
It never proves the goal (it returns `none`); it runs first. -/
@[compile_kernel (high + 2)]
ruleproc compileCollectParams , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexKernelExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ _ => do
    collectComplexKernelParams R K nrparam ncparam vars rparams cparams e 1
    return none

/-- The parameter rule of the complex sort: a term without the inputs that is not a literal and is
among `cparams` is `param i` (`complexKernelParam?`). -/
@[compile_kernel (default + 1)]
ruleproc compileParam , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexKernelExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ goal =>
    complexKernelParam? ncparam cparams vars k e goal fun idx =>
      mkAppN (mkConst ``ComplexKernelExpr.param) #[R, K, nvar, nrparam, ncparam, idx]

/-- The literal rule of the complex sort: if `e` is a numeric literal
(`KernelExpr.isKernelLiteral`), the tree is the complex `lit e`, by `eval_lit`. It runs before the
theorem rules, so that `-2` is one literal and not `neg (lit 2)`. -/
@[compile_kernel high]
ruleproc compileLit , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexKernelExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ _ => do
    let e ← instantiateMVars e
    unless KernelExpr.isKernelLiteral e do
      return none
    let litTree := mkAppN (mkConst ``ComplexKernelExpr.lit) #[R, K, nvar, nrparam, ncparam, e]
    unless ← isDefEq k litTree do
      return none
    return some (← mkAppOptM ``ComplexKernelExpr.eval_lit
      #[R, K, none, none, nvar, nrparam, ncparam, vars, rparams, cparams, e])

/-- The error rule of the complex sort: no other rule handled the term `e : K`, so `compile_kernel`
fails and names it (`throwComplexKernelUnsupported`). The theorem rules handle a term before its
subterms, so the error names the innermost unsupported subterm. -/
@[compile_kernel 0]
ruleproc compileUnsupported , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexKernelExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    throwComplexKernelUnsupported "complex" vars k e #[rparams, cparams]

end

end ComplexKernelExpr

namespace RealKernelExpr

meta section

open Lean Meta

/-- The collection rule of the real sort: on the root goal, while `rparams` or `cparams` is
still a metavariable, sets it to the captured scalars of its type (`collectComplexKernelParams`).
It never proves the goal (it returns `none`); it runs first. -/
@[compile_kernel (high + 2)]
ruleproc compileCollectParams , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealKernelExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ _ => do
    collectComplexKernelParams R K nrparam ncparam vars rparams cparams e 0
    return none

/-- The parameter rule of the real sort: a term without the inputs that is not a literal and is
among `rparams` is `param i` (`complexKernelParam?`). -/
@[compile_kernel (default + 1)]
ruleproc compileParam , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealKernelExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ goal =>
    complexKernelParam? nrparam rparams vars k e goal fun idx =>
      mkAppN (mkConst ``RealKernelExpr.param) #[R, K, nvar, nrparam, ncparam, idx]

/-- The literal rule of the real sort: if `e` is a numeric literal (`KernelExpr.isKernelLiteral`),
the tree is the real `lit e`, by `eval_lit`. -/
@[compile_kernel high]
ruleproc compileLit , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealKernelExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ _ => do
    let e ← instantiateMVars e
    unless KernelExpr.isKernelLiteral e do
      return none
    let litTree := mkAppN (mkConst ``RealKernelExpr.lit) #[R, K, nvar, nrparam, ncparam, e]
    unless ← isDefEq k litTree do
      return none
    return some (← mkAppOptM ``RealKernelExpr.eval_lit
      #[R, K, none, none, nvar, nrparam, ncparam, vars, rparams, cparams, e])

/-- The error rule of the real sort: no other rule handled the term `e : R`, so `compile_kernel`
fails and names it (`throwComplexKernelUnsupported`). -/
@[compile_kernel 0]
ruleproc compileUnsupported , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealKernelExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    throwComplexKernelUnsupported "real" vars k e #[rparams, cparams]

end

end RealKernelExpr

end NumLean
