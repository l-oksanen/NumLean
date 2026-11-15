module

public import NumLean.Kernel.Expr
public import NumLean.Kernel.ExprLemmas
public import NumLean.Kernel.Internal.Register
public import NumLean.Kernel.Internal.Compile.Meta

/-!
# The `compile_kernel` rules of `KernelExpr`

One `@[compile_kernel]` theorem for `var` and for each of the 13 operation constructors of
`KernelExpr`. A rule says: if the subtrees evaluate to `x` and `y`, then the tree built from them
evaluates to the corresponding operation applied to `x` and `y`. Used with
`apply_rulesets [compile_kernel]` on a goal `?k.eval vars params = e`, they find the tree `?k` from
the term `e`.

There are no theorem rules for `lit` and `param`: their conclusion `(lit c).eval vars params = c`
would match every term, so they are rule procedures (meta rules that check the term).
In order of priority:
* `compileCollectParams` sets `params` (and `nparam`) on the root goal when they are metavariables
  (`collectKernelParams` of `Kernel/Internal/Compile/Meta.lean`, shared with the complex rules of
  `Kernel/Internal/Compile/ComplexRules.lean`);
* `compileLit` turns a numeric literal into `lit`;
* `compileParam` turns a term without the inputs that is among `params` into `param i`;
* the theorem rules;
* `compileUnsupported` reports the innermost subterm that no rule handled.

The theorem rules and `compileParam` are matched at `.reducible` transparency.

**Callers need a `meta` import.** A rule procedure defined here runs in a module only if that
module meta-imports this one, directly or through a `public meta import` of a module it imports.
`NumLean.Kernel` (and so `NumLean`) has `public meta import` of this module, so callers
import `NumLean.Kernel` or `NumLean`, not the tactic file alone. Otherwise the tactic fails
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
