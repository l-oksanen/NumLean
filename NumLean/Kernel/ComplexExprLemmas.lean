module

public import NumLean.Kernel.ComplexExpr

/-!
# `ComplexKernelExpr` and `RealKernelExpr` evaluation lemmas

The `@[simp]` equations `ComplexKernelExpr.eval_*` and `RealKernelExpr.eval_*` (each is `rfl`: they
restate the clauses of the two `eval` functions) and the characterisations `isComplexKernel₁_iff`,
`isRealKernel₁_iff` of the unary kernel predicates by `![v]` inputs. They serve `Kernel/ComplexExpr.lean`: the lemmas `simp` uses
on complex kernel trees.
-/

@[expose] public section

namespace NumLean

variable {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}

variable (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)

namespace ComplexKernelExpr

@[simp] theorem Lemmas.eval_var (i : Fin nvar) :
    (var i : ComplexKernelExpr R K nvar nrparam ncparam).eval vars rparams cparams = vars i := rfl

open NumLean.ComplexKernelExpr.Lemmas

@[simp] theorem Lemmas.eval_param (i : Fin ncparam) :
    (param i : ComplexKernelExpr R K nvar nrparam ncparam).eval vars rparams cparams =
      cparams i := rfl

@[simp] theorem Lemmas.eval_lit (c : K) :
    (lit c : ComplexKernelExpr R K nvar nrparam ncparam).eval vars rparams cparams = c := rfl


@[simp] theorem Lemmas.eval_add (a b : ComplexKernelExpr R K nvar nrparam ncparam) :
    (a.add b).eval vars rparams cparams =
      a.eval vars rparams cparams + b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_sub (a b : ComplexKernelExpr R K nvar nrparam ncparam) :
    (a.sub b).eval vars rparams cparams =
      a.eval vars rparams cparams - b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_mul (a b : ComplexKernelExpr R K nvar nrparam ncparam) :
    (a.mul b).eval vars rparams cparams =
      a.eval vars rparams cparams * b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_div (a b : ComplexKernelExpr R K nvar nrparam ncparam) :
    (a.div b).eval vars rparams cparams =
      a.eval vars rparams cparams / b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_neg (a : ComplexKernelExpr R K nvar nrparam ncparam) :
    a.neg.eval vars rparams cparams = -a.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_conj (a : ComplexKernelExpr R K nvar nrparam ncparam) :
    a.conj.eval vars rparams cparams = star (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_make (a b : RealKernelExpr R K nvar nrparam ncparam) :
    (make a b).eval vars rparams cparams =
      RCOps.make (a.eval vars rparams cparams) (b.eval vars rparams cparams) := rfl

end ComplexKernelExpr

namespace RealKernelExpr

@[simp] theorem Lemmas.eval_param (i : Fin nrparam) :
    (param i : RealKernelExpr R K nvar nrparam ncparam).eval vars rparams cparams =
      rparams i := rfl

open NumLean.RealKernelExpr.Lemmas

@[simp] theorem Lemmas.eval_lit (c : R) :
    (lit c : RealKernelExpr R K nvar nrparam ncparam).eval vars rparams cparams = c := rfl


@[simp] theorem Lemmas.eval_add (a b : RealKernelExpr R K nvar nrparam ncparam) :
    (a.add b).eval vars rparams cparams =
      a.eval vars rparams cparams + b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_sub (a b : RealKernelExpr R K nvar nrparam ncparam) :
    (a.sub b).eval vars rparams cparams =
      a.eval vars rparams cparams - b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_mul (a b : RealKernelExpr R K nvar nrparam ncparam) :
    (a.mul b).eval vars rparams cparams =
      a.eval vars rparams cparams * b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_div (a b : RealKernelExpr R K nvar nrparam ncparam) :
    (a.div b).eval vars rparams cparams =
      a.eval vars rparams cparams / b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_neg (a : RealKernelExpr R K nvar nrparam ncparam) :
    a.neg.eval vars rparams cparams = -a.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_abs (a : RealKernelExpr R K nvar nrparam ncparam) :
    a.abs.eval vars rparams cparams = ROps.abs (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_sqrt (a : RealKernelExpr R K nvar nrparam ncparam) :
    a.sqrt.eval vars rparams cparams = ROps.sqrt (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_exp (a : RealKernelExpr R K nvar nrparam ncparam) :
    a.exp.eval vars rparams cparams = ROps.exp (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_log (a : RealKernelExpr R K nvar nrparam ncparam) :
    a.log.eval vars rparams cparams = ROps.log (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_sin (a : RealKernelExpr R K nvar nrparam ncparam) :
    a.sin.eval vars rparams cparams = ROps.sin (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_cos (a : RealKernelExpr R K nvar nrparam ncparam) :
    a.cos.eval vars rparams cparams = ROps.cos (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_min (a b : RealKernelExpr R K nvar nrparam ncparam) :
    (a.min b).eval vars rparams cparams =
      ROps.min (a.eval vars rparams cparams) (b.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_max (a b : RealKernelExpr R K nvar nrparam ncparam) :
    (a.max b).eval vars rparams cparams =
      ROps.max (a.eval vars rparams cparams) (b.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_re (a : ComplexKernelExpr R K nvar nrparam ncparam) :
    (RealKernelExpr.re a).eval vars rparams cparams = RCOps.re (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_im (a : ComplexKernelExpr R K nvar nrparam ncparam) :
    (RealKernelExpr.im a).eval vars rparams cparams = RCOps.im (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_cabs (a : ComplexKernelExpr R K nvar nrparam ncparam) :
    (RealKernelExpr.cabs a).eval vars rparams cparams = RCOps.cabs (a.eval vars rparams cparams) := rfl

end RealKernelExpr

variable {rparams : Fin nrparam → R} {cparams : Fin ncparam → K}

theorem isComplexKernel₁_iff {k : ComplexKernelExpr R K 1 nrparam ncparam} {f : K → K} :
    IsComplexKernel₁ k rparams cparams f ↔ ∀ v, k.eval ![v] rparams cparams = f v := by
  simp only [IsComplexKernel₁, IsComplexKernel, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]; rfl

theorem isRealKernel₁_iff {k : RealKernelExpr R K 1 nrparam ncparam} {f : K → R} :
    IsRealKernel₁ k rparams cparams f ↔ ∀ v, k.eval ![v] rparams cparams = f v := by
  simp only [IsRealKernel₁, IsRealKernel, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]; rfl

end NumLean
