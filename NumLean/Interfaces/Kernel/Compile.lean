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

end NumLean.KernelExpr
