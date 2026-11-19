module

public import NumLean.Kernel.Expr

/-!
# `KernelExpr` evaluation lemmas

The `@[simp]` equations `KernelExpr.eval_*` (each is `rfl`: they restate the clauses of
`KernelExpr.eval`) and the characterisations `isKernel₁_iff`, `isKernel₂_iff` of `IsKernel₁` and
`IsKernel₂` by `![v]` and `![a, b]` inputs. They serve `Kernel/Expr.lean`: the lemmas `simp` uses on kernel trees.
-/

@[expose] public section

namespace NumLean

namespace KernelExpr

variable {K : Type} [ROps K] {nvar nparam : Nat}

variable (vars : Fin nvar → K) (params : Fin nparam → K)

@[simp] theorem Lemmas.eval_var (i : Fin nvar) :
    (var i : KernelExpr K nvar nparam).eval vars params = vars i := rfl

open NumLean.KernelExpr.Lemmas

@[simp] theorem Lemmas.eval_param (i : Fin nparam) :
    (param i : KernelExpr K nvar nparam).eval vars params = params i := rfl

@[simp] theorem Lemmas.eval_lit (c : K) :
    (lit c : KernelExpr K nvar nparam).eval vars params = c := rfl

@[simp] theorem Lemmas.eval_add (a b : KernelExpr K nvar nparam) :
    (a.add b).eval vars params = a.eval vars params + b.eval vars params := rfl

@[simp] theorem Lemmas.eval_sub (a b : KernelExpr K nvar nparam) :
    (a.sub b).eval vars params = a.eval vars params - b.eval vars params := rfl

@[simp] theorem Lemmas.eval_mul (a b : KernelExpr K nvar nparam) :
    (a.mul b).eval vars params = a.eval vars params * b.eval vars params := rfl

@[simp] theorem Lemmas.eval_div (a b : KernelExpr K nvar nparam) :
    (a.div b).eval vars params = a.eval vars params / b.eval vars params := rfl

@[simp] theorem Lemmas.eval_neg (a : KernelExpr K nvar nparam) :
    a.neg.eval vars params = -a.eval vars params := rfl

@[simp] theorem Lemmas.eval_abs (a : KernelExpr K nvar nparam) :
    a.abs.eval vars params = ROps.abs (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_sqrt (a : KernelExpr K nvar nparam) :
    a.sqrt.eval vars params = ROps.sqrt (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_exp (a : KernelExpr K nvar nparam) :
    a.exp.eval vars params = ROps.exp (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_log (a : KernelExpr K nvar nparam) :
    a.log.eval vars params = ROps.log (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_sin (a : KernelExpr K nvar nparam) :
    a.sin.eval vars params = ROps.sin (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_cos (a : KernelExpr K nvar nparam) :
    a.cos.eval vars params = ROps.cos (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_min (a b : KernelExpr K nvar nparam) :
    (a.min b).eval vars params = ROps.min (a.eval vars params) (b.eval vars params) := rfl

@[simp] theorem Lemmas.eval_max (a b : KernelExpr K nvar nparam) :
    (a.max b).eval vars params = ROps.max (a.eval vars params) (b.eval vars params) := rfl

end KernelExpr

variable {K : Type} [ROps K] {nvar nparam : Nat} {k : KernelExpr K nvar nparam}
  {params : Fin nparam → K}

theorem isKernel₁_iff {k : KernelExpr K 1 nparam} {f : K → K} :
    IsKernel₁ k params f ↔ ∀ v, k.eval ![v] params = f v := by
  simp only [IsKernel₁, IsKernel, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]; rfl

theorem isKernel₂_iff {k : KernelExpr K 2 nparam} {f : K → K → K} :
    IsKernel₂ k params f ↔ ∀ a b, k.eval ![a, b] params = f a b := by
  simp only [IsKernel₂, IsKernel, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]; rfl

end NumLean
