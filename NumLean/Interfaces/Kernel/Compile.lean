module

public import NumLean.Interfaces.Kernel.Expr
public import NumLean.Interfaces.Kernel.Register

/-!
# Rule theorems of `compile_kernel`

One `@[compile_kernel]` theorem for `var` and for each of the 13 operation constructors of
`KernelExpr`. A rule says: if the subtrees evaluate to `x` and `y`, then the tree built from them
evaluates to the corresponding operation applied to `x` and `y`. Used with
`apply_rulesets [compile_kernel]` on a goal `?k.eval vars params = e`, they find the tree `?k` from
the term `e`.

There are no theorem rules for `lit` and `param`: their conclusion `(lit c).eval vars params = c`
would match every term, so they are rule procedures (meta rules that check the term).
`compileLit` (above the theorem rules) turns a numeric literal into `lit`, and `compileUnsupported`
(below every other rule) reports the innermost subterm that no rule handled.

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

/-- Whether `e` is a numeric literal of a scalar type, syntactically: `OfNat.ofNat _ n _` with a
raw natural literal `n`, `OfScientific.ofScientific _ _ m s x` with raw natural literals `m`, `x`
and `s` one of `Bool.true`, `Bool.false`, or `Neg.neg` of one of these (so that `-2.5` is one
literal). The test does not look at the scalar type, so it works at every `K`. -/
meta def isKernelLiteral (e : Lean.Expr) : Bool :=
  let isUnsigned (e : Lean.Expr) : Bool :=
    (e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.isRawNatLit) ||
      (e.isAppOfArity ``OfScientific.ofScientific 5 &&
        e.appFn!.appFn!.appArg!.isRawNatLit &&
        (e.appFn!.appArg!.isConstOf ``Bool.true || e.appFn!.appArg!.isConstOf ``Bool.false) &&
        e.appArg!.isRawNatLit)
  isUnsigned e || (e.isAppOfArity ``Neg.neg 3 && isUnsigned e.appArg!)

meta section

open Lean Meta in
/-- The literal rule: if `e` is a numeric literal (`isKernelLiteral`), the tree is `lit e`, by
`eval_lit`. It runs before the theorem rules, so that `-2.5` becomes one literal and not
`neg (lit 2.5)`. -/
@[compile_kernel high]
ruleproc compileLit , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : KernelExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ _ => do
    let e ← instantiateMVars e
    unless isKernelLiteral e do
      return none
    let litTree := mkApp4 (mkConst ``KernelExpr.lit) K nvar nparam e
    unless ← isDefEq k litTree do
      return none
    return some (← mkAppOptM ``KernelExpr.eval_lit #[K, none, nvar, nparam, vars, params, e])

open Lean Meta in
/-- The error rule: no other rule handled the term `e`, so `compile_kernel` fails and names it.
`apply_rulesets` does not catch exceptions, and the theorem rules handle a term before its
subterms, so the error names the innermost subterm that is not supported. When the tree `k` is
given rather than searched for, the error also says that the term may only differ from it. -/
@[compile_kernel 0]
ruleproc compileUnsupported , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : KernelExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ _ => do
    let e := (← instantiateMVars e).headBeta
    let k ← instantiateMVars k
    let mismatch := if k.isMVar then m!"" else m!"\nor it does not match the given tree{indentExpr k}"
    throwError "compile_kernel: unsupported term{indentExpr e}{mismatch}\n\
      Supported: the input variables, numeric literals, `+`, `-`, `*`, `/`, unary `-`, \
      `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min` and \
      `ROps.max`."

end

end NumLean.KernelExpr

namespace NumLean

/-- Proves `IsKernel k params f` (or `IsKernel₁`, `IsKernel₂`) by the `compile_kernel` ruleset,
finding the tree `k` when it is a metavariable. Meant as a default argument,
`(h : IsKernel₁ k params f := by compile_kernel)`.

The rules of `ai/notes/kernel_map_plan.md` apply:
1. the body of `f` may use the input variables, numeric literals (`OfNat`, `OfScientific`, and their
   negation, each one `lit`), `+`, `-`, `*`, `/`, unary `-`, and `ROps.abs`, `sqrt`, `exp`, `log`,
   `sin`, `cos`, `min`, `max`, each giving the constructor of that operation;
2. the tree is indexed by the arity, so it is well formed by construction;
3. captured scalars are to become parameters; the parameter rule is not added yet, so for now a
   captured scalar is an unsupported term;
4. the rules are structural, one per operation, so the proof holds at `Float64` by unfolding; on any
   other term the tactic fails with `compile_kernel: unsupported term` and the innermost
   unsupported subterm.

It runs with `maxDepth := 1000` (the default 50 would cap the nesting depth of `f`) and without
closing goals by local hypotheses. The caller's module must import `NumLean.Interfaces.Kernel` or
`NumLean`, which meta-import the rule procedures. -/
macro "compile_kernel" : tactic =>
  `(tactic| apply_rulesets (maxDepth := 1000) (assumption := false)
    [$(Lean.mkIdent `compile_kernel):ident])

end NumLean
