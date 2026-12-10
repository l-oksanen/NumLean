/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.MapExpr.Basic
public import NumLean.Interface.MapExpr.BasicLemmas
public import NumLean.Interface.MapExpr.Internal.Register
public import NumLean.Interface.MapExpr.Internal.Compile.Meta

/-!
# The `compile_map` rules of `MapExpr`

One `@[compile_map]` theorem for `var` and for each of the 14 operation constructors of
`MapExpr`. A rule says: if the subtrees evaluate to `x` and `y`, then the tree built from them
evaluates to the corresponding operation applied to `x` and `y`. Used with
`apply_rulesets [compile_map]` on a goal `?k.eval vars params = e`, they find the tree `?k` from
the term `e`.

There are no theorem rules for `lit` and `param`: their conclusion `(lit c).eval vars params = c`
would match every term, so they are rule procedures (meta rules that check the term).
In order of priority:
* `compileCollectParams` sets `params` (and `nparam`) on the root goal when they are metavariables
  (`collectMapParams` of `Interface/MapExpr/Internal/Compile/Meta.lean`, shared with the complex rules of
  `Interface/MapExpr/Internal/Compile/ComplexRules.lean`);
* `compileLit` turns a numeric literal into `lit`;
* `compileParam` turns a term without the inputs that is among `params` into `param i`;
* the theorem rules;
* `compileUnsupported` reports the innermost subterm that no rule handled.

The theorem rules and `compileParam` are matched at `.reducible` transparency.

Callers import `NumLean.Interface.MapExpr` or `NumLean`, which meta-import this module (see `Interface/MapExpr.lean`).
-/

@[expose] public section

namespace NumLean.MapExpr

variable {K : Type} [ROps K] {nvar nparam : Nat} {vars : Fin nvar → K} {params : Fin nparam → K}

@[compile_map]
theorem Lemmas.compile_var (i : Fin nvar) :
    (var i : MapExpr K nvar nparam).eval vars params = vars i := rfl

open NumLean.MapExpr.Lemmas

@[compile_map]
theorem Lemmas.compile_add {a b : MapExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.add b).eval vars params = x + y := by
  rw [eval_add, ha, hb]

@[compile_map]
theorem Lemmas.compile_sub {a b : MapExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.sub b).eval vars params = x - y := by
  rw [eval_sub, ha, hb]

@[compile_map]
theorem Lemmas.compile_mul {a b : MapExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.mul b).eval vars params = x * y := by
  rw [eval_mul, ha, hb]

@[compile_map]
theorem Lemmas.compile_div {a b : MapExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.div b).eval vars params = x / y := by
  rw [eval_div, ha, hb]

@[compile_map]
theorem Lemmas.compile_neg {a : MapExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.neg.eval vars params = -x := by
  rw [eval_neg, ha]

@[compile_map]
theorem Lemmas.compile_abs {a : MapExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.abs.eval vars params = ROps.abs x := by
  rw [eval_abs, ha]

@[compile_map]
theorem Lemmas.compile_sqrt {a : MapExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.sqrt.eval vars params = ROps.sqrt x := by
  rw [eval_sqrt, ha]

@[compile_map]
theorem Lemmas.compile_exp {a : MapExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.exp.eval vars params = ROps.exp x := by
  rw [eval_exp, ha]

@[compile_map]
theorem Lemmas.compile_log {a : MapExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.log.eval vars params = ROps.log x := by
  rw [eval_log, ha]

@[compile_map]
theorem Lemmas.compile_sin {a : MapExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.sin.eval vars params = ROps.sin x := by
  rw [eval_sin, ha]

@[compile_map]
theorem Lemmas.compile_cos {a : MapExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : a.cos.eval vars params = ROps.cos x := by
  rw [eval_cos, ha]

@[compile_map]
theorem Lemmas.compile_min {a b : MapExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.min b).eval vars params = ROps.min x y := by
  rw [eval_min, ha, hb]

@[compile_map]
theorem Lemmas.compile_max {a b : MapExpr K nvar nparam} {x y : K}
    (ha : a.eval vars params = x) (hb : b.eval vars params = y) :
    (a.max b).eval vars params = ROps.max x y := by
  rw [eval_max, ha, hb]

@[compile_map]
theorem Lemmas.compile_npow {n : Nat} {a : MapExpr K nvar nparam} {x : K}
    (ha : a.eval vars params = x) : (a.npow n).eval vars params = x ^ n := by
  rw [eval_npow, ha]

meta section

open Lean Meta in
/-- The collection rule: on the root goal, while `params` is still a metavariable, sets `params` to
`![t₀, …, tₙ₋₁]`, the parameters of the term, and `nparam` to their count
(`collectMapParams`). It never proves the goal (it returns `none`), so the other rules run next;
it runs first. -/
@[compile_map (high + 2)]
ruleproc compileCollectParams , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : MapExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ _ => do
    collectMapParams #[K] #[nparam] #[params] #[""] vars e 0
    return none

open Lean Meta in
/-- The parameter rule: a term `e` that does not contain the inputs and is not a literal is the
parameter `param i`, where `params` is `![…]` with `e` at index `i` (compared syntactically).
The proof is `Eq.refl`: `(param i).eval vars params` reduces to `params i`, which is `e`. If `e` is
not among the parameters it returns `none`, so the theorem rules (or the error) handle it. -/
@[compile_map (default + 1)]
ruleproc compileParam , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : MapExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ goal =>
    mapParam? nparam params vars k e goal fun idx =>
      mkApp4 (mkConst ``MapExpr.param) K nvar nparam idx

open Lean Meta in
/-- The literal rule: if `e` is a numeric literal (`NumLit.isNumLit`), the tree is `lit e`, by
`eval_lit`. It runs before the theorem rules, so that `-2.5` becomes one literal and not
`neg (lit 2.5)`. -/
@[compile_map high]
ruleproc compileLit , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : MapExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ _ =>
    mapLit? e k (mkApp4 (mkConst ``MapExpr.lit) K nvar nparam) fun e =>
      mkAppOptM ``MapExpr.Lemmas.eval_lit #[K, none, nvar, nparam, vars, params, e]

open Lean Meta in
/-- The error rule: no other rule handled the term `e`, so `compile_map` fails and names it.
`apply_rulesets` does not catch exceptions, and the theorem rules handle a term before its
subterms, so the error names the innermost subterm that is not supported. When the tree `k` is
given rather than searched for, the error also says that the term may only differ from it. -/
@[compile_map 0]
ruleproc compileUnsupported , {K : Type} [ROps K] {nvar nparam : Nat} (vars : Fin nvar → K)
    (params : Fin nparam → K) (k : MapExpr K nvar nparam) (e : K) :
    k.eval vars params = e :=
  fun _ _ =>
    throwMapUnsupported "" "the input variables, numeric literals, captured scalars \
      (parameters), `+`, `-`, `*`, `/`, unary `-`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, \
      `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min`, `ROps.max` and `x ^ n` (a literal `n : Nat`)." vars k e #[params]

end

end NumLean.MapExpr
