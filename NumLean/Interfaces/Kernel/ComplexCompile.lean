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
* a literal rule per sort (priority `high`): a numeric literal (`KernelExpr.isKernelLiteral`) is
  `lit` of the goal's sort, so `(2 : Complex64)` is a complex `lit` and `(0.5 : Float64)` a real
  `lit`;
* an unsupported-term rule per sort (priority `0`), which names the innermost subterm no other rule
  handled.

The goal's sort is the type of the tree, so a rule of one sort never applies to a goal of the other
(the conclusions have different `eval` heads). The theorem rules are matched at `.reducible`
transparency. Captured scalars (parameters) are not handled yet: a term without the inputs that is
not a literal is reported as unsupported.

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

open Lean Meta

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

end

namespace ComplexKernelExpr

meta section

open Lean Meta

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
