/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.MapExpr.Complex
public import NumLean.Interface.MapExpr.ComplexLemmas
public import NumLean.Interface.MapExpr.Internal.Register
public import NumLean.Interface.MapExpr.Internal.Compile.Meta
public import NumLean.Interface.MapExpr.Internal.Compile.Rules

/-!
# `compile_map` rules for complex kernels

The rules of the `compile_map` ruleset (`Interface/MapExpr/Compile.lean`) for the two-sorted complex kernel
expression `ComplexMapExpr`/`RealMapExpr` (`Interface/MapExpr/Complex.lean`). With them,
`compile_map` proves `IsComplexMap₁ k rparams cparams f`, `IsComplexMap₂ …` and
`IsRealMap₁ …` goals and finds the tree `k` when it is a metavariable.

As for `MapExpr`, they are structural (one rule per operation, as in `Interface/MapExpr/Compile.lean`):
* one `@[compile_map]` theorem per constructor: for the complex sort `var`, `add`, `sub`, `mul`,
  `div`, `neg`, `conj` (`star`) and the crossing `make` (`RCOps.make`, two real subtrees); for the
  real sort the `ROps` operations `add` … `max` and the crossings `re`, `im`, `cabs`
  (`RCOps.re/im/cabs`, one complex subtree each);
* a collection rule per sort (priority `high + 2`): on the root goal, the captured scalars of either
  sort become parameters. While `rparams` or `cparams` is a metavariable, it is set to `![t₀, …]`,
  the maximal subterms of its type (`R` or `K`) that do not contain the inputs and are not literals,
  deduplicated, in order of first occurrence (`MapExpr.collectMapParams`), and `nrparam` or
  `ncparam` to their count;
* a literal rule per sort (priority `high`): a numeric literal (`NumLit.isNumLit`) is
  `lit` of the goal's sort, so `(2 : Complex64)` is a complex `lit` and `(0.5 : Float64)` a real
  `lit`;
* a parameter rule per sort (priority `default + 1`): a term without the inputs that is among the
  sort's parameters is `param i`;
* an unsupported-term rule per sort (priority `0`), which names the innermost subterm no other rule
  handled.

The goal's sort is the type of the tree, so a rule of one sort never applies to a goal of the other
(the conclusions have different `eval` heads). The theorem rules are matched at `.reducible`
transparency, the parameters are compared syntactically.

`compile_map` (`evalCompileMap`) also handles these goals under binders the elaborator has
closed (a `fun c =>`, a `do` loop, `have`, `let`), as for `IsMap`.

The rule procedures are short calls of the meta helpers of `Interface/MapExpr/Internal/Compile/Meta.lean`, shared with
`Interface/MapExpr/Internal/Compile/Rules.lean`.

Callers import `NumLean.Interface.MapExpr` or `NumLean`, which meta-import this module (see `Interface/MapExpr.lean`).
-/

@[expose] public section

namespace NumLean

variable {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat} {vars : Fin nvar → K}
  {rparams : Fin nrparam → R} {cparams : Fin ncparam → K}

namespace ComplexMapExpr

@[compile_map]
theorem Lemmas.compile_var (i : Fin nvar) :
    (var i : ComplexMapExpr R K nvar nrparam ncparam).eval vars rparams cparams = vars i := rfl

open NumLean.ComplexMapExpr.Lemmas

@[compile_map]
theorem Lemmas.compile_add {a b : ComplexMapExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.add b).eval vars rparams cparams = x + y := by
  rw [eval_add, ha, hb]

@[compile_map]
theorem Lemmas.compile_sub {a b : ComplexMapExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.sub b).eval vars rparams cparams = x - y := by
  rw [eval_sub, ha, hb]

@[compile_map]
theorem Lemmas.compile_mul {a b : ComplexMapExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.mul b).eval vars rparams cparams = x * y := by
  rw [eval_mul, ha, hb]

@[compile_map]
theorem Lemmas.compile_div {a b : ComplexMapExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.div b).eval vars rparams cparams = x / y := by
  rw [eval_div, ha, hb]

@[compile_map]
theorem Lemmas.compile_neg {a : ComplexMapExpr R K nvar nrparam ncparam} {x : K}
    (ha : a.eval vars rparams cparams = x) : a.neg.eval vars rparams cparams = -x := by
  rw [eval_neg, ha]

@[compile_map]
theorem Lemmas.compile_conj {a : ComplexMapExpr R K nvar nrparam ncparam} {x : K}
    (ha : a.eval vars rparams cparams = x) : a.conj.eval vars rparams cparams = star x := by
  rw [eval_conj, ha]

@[compile_map]
theorem Lemmas.compile_make {a b : RealMapExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (make a b).eval vars rparams cparams = RCOps.make x y := by
  rw [eval_make, ha, hb]

end ComplexMapExpr

namespace RealMapExpr

@[compile_map]
theorem Lemmas.compile_add {a b : RealMapExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.add b).eval vars rparams cparams = x + y := by
  rw [eval_add, ha, hb]

open NumLean.RealMapExpr.Lemmas

@[compile_map]
theorem Lemmas.compile_sub {a b : RealMapExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.sub b).eval vars rparams cparams = x - y := by
  rw [eval_sub, ha, hb]

@[compile_map]
theorem Lemmas.compile_mul {a b : RealMapExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.mul b).eval vars rparams cparams = x * y := by
  rw [eval_mul, ha, hb]

@[compile_map]
theorem Lemmas.compile_div {a b : RealMapExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.div b).eval vars rparams cparams = x / y := by
  rw [eval_div, ha, hb]

@[compile_map]
theorem Lemmas.compile_neg {a : RealMapExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.neg.eval vars rparams cparams = -x := by
  rw [eval_neg, ha]

@[compile_map]
theorem Lemmas.compile_abs {a : RealMapExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.abs.eval vars rparams cparams = ROps.abs x := by
  rw [eval_abs, ha]

@[compile_map]
theorem Lemmas.compile_sqrt {a : RealMapExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.sqrt.eval vars rparams cparams = ROps.sqrt x := by
  rw [eval_sqrt, ha]

@[compile_map]
theorem Lemmas.compile_exp {a : RealMapExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.exp.eval vars rparams cparams = ROps.exp x := by
  rw [eval_exp, ha]

@[compile_map]
theorem Lemmas.compile_log {a : RealMapExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.log.eval vars rparams cparams = ROps.log x := by
  rw [eval_log, ha]

@[compile_map]
theorem Lemmas.compile_sin {a : RealMapExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.sin.eval vars rparams cparams = ROps.sin x := by
  rw [eval_sin, ha]

@[compile_map]
theorem Lemmas.compile_cos {a : RealMapExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.cos.eval vars rparams cparams = ROps.cos x := by
  rw [eval_cos, ha]

@[compile_map]
theorem Lemmas.compile_npow {n : Nat} {a : RealMapExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : (a.npow n).eval vars rparams cparams = x ^ n := by
  rw [eval_npow, ha]

@[compile_map]
theorem Lemmas.compile_min {a b : RealMapExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.min b).eval vars rparams cparams = ROps.min x y := by
  rw [eval_min, ha, hb]

@[compile_map]
theorem Lemmas.compile_max {a b : RealMapExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.max b).eval vars rparams cparams = ROps.max x y := by
  rw [eval_max, ha, hb]

@[compile_map]
theorem Lemmas.compile_re {a : ComplexMapExpr R K nvar nrparam ncparam} {z : K}
    (ha : a.eval vars rparams cparams = z) :
    (RealMapExpr.re a).eval vars rparams cparams = RCOps.re z := by
  rw [eval_re, ha]

@[compile_map]
theorem Lemmas.compile_im {a : ComplexMapExpr R K nvar nrparam ncparam} {z : K}
    (ha : a.eval vars rparams cparams = z) :
    (RealMapExpr.im a).eval vars rparams cparams = RCOps.im z := by
  rw [eval_im, ha]

@[compile_map]
theorem Lemmas.compile_cabs {a : ComplexMapExpr R K nvar nrparam ncparam} {z : K}
    (ha : a.eval vars rparams cparams = z) :
    (RealMapExpr.cabs a).eval vars rparams cparams = RCOps.cabs z := by
  rw [eval_cabs, ha]

end RealMapExpr

meta section

/-- The `Supported:` list of the unsupported-term rules of the complex kernel
(`MapExpr.throwMapUnsupported`). -/
def complexKernelSupported : String :=
  "the input variables, numeric literals, captured scalars (parameters), `+`, `-`, \
    `*`, `/`, unary `-`, `star`, `RCOps.make`, `RCOps.re`, `RCOps.im`, `RCOps.cabs`, \
    `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min`, \
    `ROps.max` and `x ^ n` (a literal `n : Nat`)."

end

namespace ComplexMapExpr

meta section

open Lean Meta

/-- The collection rule of the complex sort: on the root goal, while `rparams` or `cparams` is
still a metavariable, sets it to the captured scalars of its type
(`MapExpr.collectMapParams`).
It never proves the goal (it returns `none`); it runs first. -/
@[compile_map (high + 2)]
ruleproc compileCollectParams , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexMapExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ _ => do
    MapExpr.collectMapParams #[R, K] #[nrparam, ncparam] #[rparams, cparams]
      #["real ", "complex "] vars e 1
    return none

/-- The parameter rule of the complex sort: a term without the inputs that is not a literal and is
among `cparams` is `param i` (`MapExpr.mapParam?`). -/
@[compile_map (default + 1)]
ruleproc compileParam , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexMapExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ goal =>
    MapExpr.mapParam? ncparam cparams vars k e goal fun idx =>
      mkAppN (mkConst ``ComplexMapExpr.param) #[R, K, nvar, nrparam, ncparam, idx]

/-- The literal rule of the complex sort: if `e` is a numeric literal
(`NumLit.isNumLit`), the tree is the complex `lit e`, by `eval_lit`. It runs before the
theorem rules, so that `-2` is one literal and not `neg (lit 2)`. -/
@[compile_map high]
ruleproc compileLit , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexMapExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    MapExpr.mapLit? e k
      (fun e => mkAppN (mkConst ``ComplexMapExpr.lit) #[R, K, nvar, nrparam, ncparam, e])
      fun e => mkAppOptM ``ComplexMapExpr.Lemmas.eval_lit
        #[R, K, none, none, nvar, nrparam, ncparam, vars, rparams, cparams, e]

/-- The error rule of the complex sort: no other rule handled the term `e : K`, so `compile_map`
fails and names it (`MapExpr.throwMapUnsupported`). The theorem rules handle a term before its
subterms, so the error names the innermost unsupported subterm. -/
@[compile_map 0]
ruleproc compileUnsupported , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexMapExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    MapExpr.throwMapUnsupported "complex" complexKernelSupported vars k e #[rparams, cparams]

end

end ComplexMapExpr

namespace RealMapExpr

meta section

open Lean Meta

/-- The collection rule of the real sort: on the root goal, while `rparams` or `cparams` is
still a metavariable, sets it to the captured scalars of its type
(`MapExpr.collectMapParams`).
It never proves the goal (it returns `none`); it runs first. -/
@[compile_map (high + 2)]
ruleproc compileCollectParams , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealMapExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ _ => do
    MapExpr.collectMapParams #[R, K] #[nrparam, ncparam] #[rparams, cparams]
      #["real ", "complex "] vars e 0
    return none

/-- The parameter rule of the real sort: a term without the inputs that is not a literal and is
among `rparams` is `param i` (`MapExpr.mapParam?`). -/
@[compile_map (default + 1)]
ruleproc compileParam , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealMapExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ goal =>
    MapExpr.mapParam? nrparam rparams vars k e goal fun idx =>
      mkAppN (mkConst ``RealMapExpr.param) #[R, K, nvar, nrparam, ncparam, idx]

/-- The literal rule of the real sort: if `e` is a numeric literal (`NumLit.isNumLit`),
the tree is the real `lit e`, by `eval_lit`. -/
@[compile_map high]
ruleproc compileLit , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealMapExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    MapExpr.mapLit? e k
      (fun e => mkAppN (mkConst ``RealMapExpr.lit) #[R, K, nvar, nrparam, ncparam, e])
      fun e => mkAppOptM ``RealMapExpr.Lemmas.eval_lit
        #[R, K, none, none, nvar, nrparam, ncparam, vars, rparams, cparams, e]

/-- The error rule of the real sort: no other rule handled the term `e : R`, so `compile_map`
fails and names it (`MapExpr.throwMapUnsupported`). -/
@[compile_map 0]
ruleproc compileUnsupported , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealMapExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    MapExpr.throwMapUnsupported "real" complexKernelSupported vars k e #[rparams, cparams]

end

end RealMapExpr

end NumLean
