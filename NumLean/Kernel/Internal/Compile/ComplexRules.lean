module

public import NumLean.Kernel.ComplexExpr
public import NumLean.Kernel.ComplexExprLemmas
public import NumLean.Kernel.Internal.Register
public import NumLean.Kernel.Internal.Compile.Meta
public import NumLean.Kernel.Internal.Compile.Rules

/-!
# `compile_kernel` rules for complex kernels

The rules of the `compile_kernel` ruleset (`Kernel/Compile.lean`) for the two-sorted complex kernel
expression `ComplexKernelExpr`/`RealKernelExpr` (`Kernel/ComplexExpr.lean`). With them,
`compile_kernel` proves `IsComplexKernel₁ k rparams cparams f`, `IsComplexKernel₂ …` and
`IsRealKernel₁ …` goals and finds the tree `k` when it is a metavariable.

As for `KernelExpr`, they are structural (one rule per operation, as in `Kernel/Compile.lean`):
* one `@[compile_kernel]` theorem per constructor: for the complex sort `var`, `add`, `sub`, `mul`,
  `div`, `neg`, `conj` (`star`) and the crossing `make` (`RCOps.make`, two real subtrees); for the
  real sort the `ROps` operations `add` … `max` and the crossings `re`, `im`, `cabs`
  (`RCOps.re/im/cabs`, one complex subtree each);
* a collection rule per sort (priority `high + 2`): on the root goal, the captured scalars of either
  sort become parameters. While `rparams` or `cparams` is a metavariable, it is set to `![t₀, …]`,
  the maximal subterms of its type (`R` or `K`) that do not contain the inputs and are not literals,
  deduplicated, in order of first occurrence (`KernelExpr.collectKernelParams`), and `nrparam` or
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

`compile_kernel` (`evalCompileKernel`) also handles these goals under binders the elaborator has
closed (a `fun c =>`, a `do` loop, `have`, `let`), as for `IsKernel`.

The rule procedures are short calls of the meta helpers of `Kernel/Internal/Compile/Meta.lean`, shared with
`Kernel/Internal/Compile/Rules.lean`.

Callers import `NumLean.Kernel` or `NumLean`, which meta-import this module (see `Kernel.lean`).
-/

@[expose] public section

namespace NumLean

variable {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat} {vars : Fin nvar → K}
  {rparams : Fin nrparam → R} {cparams : Fin ncparam → K}

namespace ComplexKernelExpr

@[compile_kernel]
theorem Lemmas.compile_var (i : Fin nvar) :
    (var i : ComplexKernelExpr R K nvar nrparam ncparam).eval vars rparams cparams = vars i := rfl

open NumLean.ComplexKernelExpr.Lemmas

@[compile_kernel]
theorem Lemmas.compile_add {a b : ComplexKernelExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.add b).eval vars rparams cparams = x + y := by
  rw [eval_add, ha, hb]

@[compile_kernel]
theorem Lemmas.compile_sub {a b : ComplexKernelExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.sub b).eval vars rparams cparams = x - y := by
  rw [eval_sub, ha, hb]

@[compile_kernel]
theorem Lemmas.compile_mul {a b : ComplexKernelExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.mul b).eval vars rparams cparams = x * y := by
  rw [eval_mul, ha, hb]

@[compile_kernel]
theorem Lemmas.compile_div {a b : ComplexKernelExpr R K nvar nrparam ncparam} {x y : K}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.div b).eval vars rparams cparams = x / y := by
  rw [eval_div, ha, hb]

@[compile_kernel]
theorem Lemmas.compile_neg {a : ComplexKernelExpr R K nvar nrparam ncparam} {x : K}
    (ha : a.eval vars rparams cparams = x) : a.neg.eval vars rparams cparams = -x := by
  rw [eval_neg, ha]

@[compile_kernel]
theorem Lemmas.compile_conj {a : ComplexKernelExpr R K nvar nrparam ncparam} {x : K}
    (ha : a.eval vars rparams cparams = x) : a.conj.eval vars rparams cparams = star x := by
  rw [eval_conj, ha]

@[compile_kernel]
theorem Lemmas.compile_make {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (make a b).eval vars rparams cparams = RCOps.make x y := by
  rw [eval_make, ha, hb]

end ComplexKernelExpr

namespace RealKernelExpr

@[compile_kernel]
theorem Lemmas.compile_add {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.add b).eval vars rparams cparams = x + y := by
  rw [eval_add, ha, hb]

open NumLean.RealKernelExpr.Lemmas

@[compile_kernel]
theorem Lemmas.compile_sub {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.sub b).eval vars rparams cparams = x - y := by
  rw [eval_sub, ha, hb]

@[compile_kernel]
theorem Lemmas.compile_mul {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.mul b).eval vars rparams cparams = x * y := by
  rw [eval_mul, ha, hb]

@[compile_kernel]
theorem Lemmas.compile_div {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.div b).eval vars rparams cparams = x / y := by
  rw [eval_div, ha, hb]

@[compile_kernel]
theorem Lemmas.compile_neg {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.neg.eval vars rparams cparams = -x := by
  rw [eval_neg, ha]

@[compile_kernel]
theorem Lemmas.compile_abs {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.abs.eval vars rparams cparams = ROps.abs x := by
  rw [eval_abs, ha]

@[compile_kernel]
theorem Lemmas.compile_sqrt {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.sqrt.eval vars rparams cparams = ROps.sqrt x := by
  rw [eval_sqrt, ha]

@[compile_kernel]
theorem Lemmas.compile_exp {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.exp.eval vars rparams cparams = ROps.exp x := by
  rw [eval_exp, ha]

@[compile_kernel]
theorem Lemmas.compile_log {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.log.eval vars rparams cparams = ROps.log x := by
  rw [eval_log, ha]

@[compile_kernel]
theorem Lemmas.compile_sin {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.sin.eval vars rparams cparams = ROps.sin x := by
  rw [eval_sin, ha]

@[compile_kernel]
theorem Lemmas.compile_cos {a : RealKernelExpr R K nvar nrparam ncparam} {x : R}
    (ha : a.eval vars rparams cparams = x) : a.cos.eval vars rparams cparams = ROps.cos x := by
  rw [eval_cos, ha]

@[compile_kernel]
theorem Lemmas.compile_min {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.min b).eval vars rparams cparams = ROps.min x y := by
  rw [eval_min, ha, hb]

@[compile_kernel]
theorem Lemmas.compile_max {a b : RealKernelExpr R K nvar nrparam ncparam} {x y : R}
    (ha : a.eval vars rparams cparams = x) (hb : b.eval vars rparams cparams = y) :
    (a.max b).eval vars rparams cparams = ROps.max x y := by
  rw [eval_max, ha, hb]

@[compile_kernel]
theorem Lemmas.compile_re {a : ComplexKernelExpr R K nvar nrparam ncparam} {z : K}
    (ha : a.eval vars rparams cparams = z) :
    (RealKernelExpr.re a).eval vars rparams cparams = RCOps.re z := by
  rw [eval_re, ha]

@[compile_kernel]
theorem Lemmas.compile_im {a : ComplexKernelExpr R K nvar nrparam ncparam} {z : K}
    (ha : a.eval vars rparams cparams = z) :
    (RealKernelExpr.im a).eval vars rparams cparams = RCOps.im z := by
  rw [eval_im, ha]

@[compile_kernel]
theorem Lemmas.compile_cabs {a : ComplexKernelExpr R K nvar nrparam ncparam} {z : K}
    (ha : a.eval vars rparams cparams = z) :
    (RealKernelExpr.cabs a).eval vars rparams cparams = RCOps.cabs z := by
  rw [eval_cabs, ha]

end RealKernelExpr

meta section

/-- The `Supported:` list of the unsupported-term rules of the complex kernel
(`KernelExpr.throwKernelUnsupported`). -/
def complexKernelSupported : String :=
  "the input variables, numeric literals, captured scalars (parameters), `+`, `-`, \
    `*`, `/`, unary `-`, `star`, `RCOps.make`, `RCOps.re`, `RCOps.im`, `RCOps.cabs`, \
    `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min` and \
    `ROps.max`."

end

namespace ComplexKernelExpr

meta section

open Lean Meta

/-- The collection rule of the complex sort: on the root goal, while `rparams` or `cparams` is
still a metavariable, sets it to the captured scalars of its type
(`KernelExpr.collectKernelParams`).
It never proves the goal (it returns `none`); it runs first. -/
@[compile_kernel (high + 2)]
ruleproc compileCollectParams , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexKernelExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ _ => do
    KernelExpr.collectKernelParams #[R, K] #[nrparam, ncparam] #[rparams, cparams]
      #["real ", "complex "] vars e 1
    return none

/-- The parameter rule of the complex sort: a term without the inputs that is not a literal and is
among `cparams` is `param i` (`KernelExpr.kernelParam?`). -/
@[compile_kernel (default + 1)]
ruleproc compileParam , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexKernelExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ goal =>
    KernelExpr.kernelParam? ncparam cparams vars k e goal fun idx =>
      mkAppN (mkConst ``ComplexKernelExpr.param) #[R, K, nvar, nrparam, ncparam, idx]

/-- The literal rule of the complex sort: if `e` is a numeric literal
(`KernelExpr.isKernelLiteral`), the tree is the complex `lit e`, by `eval_lit`. It runs before the
theorem rules, so that `-2` is one literal and not `neg (lit 2)`. -/
@[compile_kernel high]
ruleproc compileLit , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexKernelExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    KernelExpr.kernelLit? e k
      (fun e => mkAppN (mkConst ``ComplexKernelExpr.lit) #[R, K, nvar, nrparam, ncparam, e])
      fun e => mkAppOptM ``ComplexKernelExpr.Lemmas.eval_lit
        #[R, K, none, none, nvar, nrparam, ncparam, vars, rparams, cparams, e]

/-- The error rule of the complex sort: no other rule handled the term `e : K`, so `compile_kernel`
fails and names it (`KernelExpr.throwKernelUnsupported`). The theorem rules handle a term before its
subterms, so the error names the innermost unsupported subterm. -/
@[compile_kernel 0]
ruleproc compileUnsupported , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : ComplexKernelExpr R K nvar nrparam ncparam) (e : K) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    KernelExpr.throwKernelUnsupported "complex" complexKernelSupported vars k e #[rparams, cparams]

end

end ComplexKernelExpr

namespace RealKernelExpr

meta section

open Lean Meta

/-- The collection rule of the real sort: on the root goal, while `rparams` or `cparams` is
still a metavariable, sets it to the captured scalars of its type
(`KernelExpr.collectKernelParams`).
It never proves the goal (it returns `none`); it runs first. -/
@[compile_kernel (high + 2)]
ruleproc compileCollectParams , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealKernelExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ _ => do
    KernelExpr.collectKernelParams #[R, K] #[nrparam, ncparam] #[rparams, cparams]
      #["real ", "complex "] vars e 0
    return none

/-- The parameter rule of the real sort: a term without the inputs that is not a literal and is
among `rparams` is `param i` (`KernelExpr.kernelParam?`). -/
@[compile_kernel (default + 1)]
ruleproc compileParam , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealKernelExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ goal =>
    KernelExpr.kernelParam? nrparam rparams vars k e goal fun idx =>
      mkAppN (mkConst ``RealKernelExpr.param) #[R, K, nvar, nrparam, ncparam, idx]

/-- The literal rule of the real sort: if `e` is a numeric literal (`KernelExpr.isKernelLiteral`),
the tree is the real `lit e`, by `eval_lit`. -/
@[compile_kernel high]
ruleproc compileLit , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealKernelExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    KernelExpr.kernelLit? e k
      (fun e => mkAppN (mkConst ``RealKernelExpr.lit) #[R, K, nvar, nrparam, ncparam, e])
      fun e => mkAppOptM ``RealKernelExpr.Lemmas.eval_lit
        #[R, K, none, none, nvar, nrparam, ncparam, vars, rparams, cparams, e]

/-- The error rule of the real sort: no other rule handled the term `e : R`, so `compile_kernel`
fails and names it (`KernelExpr.throwKernelUnsupported`). -/
@[compile_kernel 0]
ruleproc compileUnsupported , {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (k : RealKernelExpr R K nvar nrparam ncparam) (e : R) :
    k.eval vars rparams cparams = e :=
  fun _ _ =>
    KernelExpr.throwKernelUnsupported "real" complexKernelSupported vars k e #[rparams, cparams]

end

end RealKernelExpr

end NumLean
