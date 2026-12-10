/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.MapExpr.Complex

/-!
# `ComplexMapExpr` and `RealMapExpr` evaluation lemmas

The `@[simp]` equations `ComplexMapExpr.eval_*` and `RealMapExpr.eval_*` (each is `rfl`: they
restate the clauses of the two `eval` functions) and the characterisations
`ComplexMapExpr.Lemmas.isComplexMap₁_iff`, `RealMapExpr.Lemmas.isRealMap₁_iff` of the unary kernel predicates by
`![v]` inputs. They serve `Interface/MapExpr/Complex.lean`: the lemmas `simp` uses on complex kernel trees.
-/

@[expose] public section

namespace NumLean

variable {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}

variable (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)

namespace ComplexMapExpr

@[simp] theorem Lemmas.eval_var (i : Fin nvar) :
    (var i : ComplexMapExpr R K nvar nrparam ncparam).eval vars rparams cparams = vars i := rfl

open NumLean.ComplexMapExpr.Lemmas

@[simp] theorem Lemmas.eval_param (i : Fin ncparam) :
    (param i : ComplexMapExpr R K nvar nrparam ncparam).eval vars rparams cparams =
      cparams i := rfl

@[simp] theorem Lemmas.eval_lit (c : K) :
    (lit c : ComplexMapExpr R K nvar nrparam ncparam).eval vars rparams cparams = c := rfl


@[simp] theorem Lemmas.eval_add (a b : ComplexMapExpr R K nvar nrparam ncparam) :
    (a.add b).eval vars rparams cparams =
      a.eval vars rparams cparams + b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_sub (a b : ComplexMapExpr R K nvar nrparam ncparam) :
    (a.sub b).eval vars rparams cparams =
      a.eval vars rparams cparams - b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_mul (a b : ComplexMapExpr R K nvar nrparam ncparam) :
    (a.mul b).eval vars rparams cparams =
      a.eval vars rparams cparams * b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_div (a b : ComplexMapExpr R K nvar nrparam ncparam) :
    (a.div b).eval vars rparams cparams =
      a.eval vars rparams cparams / b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_neg (a : ComplexMapExpr R K nvar nrparam ncparam) :
    a.neg.eval vars rparams cparams = -a.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_conj (a : ComplexMapExpr R K nvar nrparam ncparam) :
    a.conj.eval vars rparams cparams = star (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_make (a b : RealMapExpr R K nvar nrparam ncparam) :
    (make a b).eval vars rparams cparams =
      RCOps.make (a.eval vars rparams cparams) (b.eval vars rparams cparams) := rfl

end ComplexMapExpr

namespace RealMapExpr

@[simp] theorem Lemmas.eval_param (i : Fin nrparam) :
    (param i : RealMapExpr R K nvar nrparam ncparam).eval vars rparams cparams =
      rparams i := rfl

open NumLean.RealMapExpr.Lemmas

@[simp] theorem Lemmas.eval_lit (c : R) :
    (lit c : RealMapExpr R K nvar nrparam ncparam).eval vars rparams cparams = c := rfl


@[simp] theorem Lemmas.eval_add (a b : RealMapExpr R K nvar nrparam ncparam) :
    (a.add b).eval vars rparams cparams =
      a.eval vars rparams cparams + b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_sub (a b : RealMapExpr R K nvar nrparam ncparam) :
    (a.sub b).eval vars rparams cparams =
      a.eval vars rparams cparams - b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_mul (a b : RealMapExpr R K nvar nrparam ncparam) :
    (a.mul b).eval vars rparams cparams =
      a.eval vars rparams cparams * b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_div (a b : RealMapExpr R K nvar nrparam ncparam) :
    (a.div b).eval vars rparams cparams =
      a.eval vars rparams cparams / b.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_neg (a : RealMapExpr R K nvar nrparam ncparam) :
    a.neg.eval vars rparams cparams = -a.eval vars rparams cparams := rfl

@[simp] theorem Lemmas.eval_abs (a : RealMapExpr R K nvar nrparam ncparam) :
    a.abs.eval vars rparams cparams = ROps.abs (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_sqrt (a : RealMapExpr R K nvar nrparam ncparam) :
    a.sqrt.eval vars rparams cparams = ROps.sqrt (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_exp (a : RealMapExpr R K nvar nrparam ncparam) :
    a.exp.eval vars rparams cparams = ROps.exp (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_log (a : RealMapExpr R K nvar nrparam ncparam) :
    a.log.eval vars rparams cparams = ROps.log (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_sin (a : RealMapExpr R K nvar nrparam ncparam) :
    a.sin.eval vars rparams cparams = ROps.sin (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_cos (a : RealMapExpr R K nvar nrparam ncparam) :
    a.cos.eval vars rparams cparams = ROps.cos (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_npow (n : Nat) (a : RealMapExpr R K nvar nrparam ncparam) :
    (a.npow n).eval vars rparams cparams = a.eval vars rparams cparams ^ n := rfl

@[simp] theorem Lemmas.eval_min (a b : RealMapExpr R K nvar nrparam ncparam) :
    (a.min b).eval vars rparams cparams =
      ROps.min (a.eval vars rparams cparams) (b.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_max (a b : RealMapExpr R K nvar nrparam ncparam) :
    (a.max b).eval vars rparams cparams =
      ROps.max (a.eval vars rparams cparams) (b.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_re (a : ComplexMapExpr R K nvar nrparam ncparam) :
    (RealMapExpr.re a).eval vars rparams cparams = RCOps.re (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_im (a : ComplexMapExpr R K nvar nrparam ncparam) :
    (RealMapExpr.im a).eval vars rparams cparams = RCOps.im (a.eval vars rparams cparams) := rfl

@[simp] theorem Lemmas.eval_cabs (a : ComplexMapExpr R K nvar nrparam ncparam) :
    (RealMapExpr.cabs a).eval vars rparams cparams = RCOps.cabs (a.eval vars rparams cparams) := rfl

end RealMapExpr

variable {rparams : Fin nrparam → R} {cparams : Fin ncparam → K}

theorem ComplexMapExpr.Lemmas.isComplexMap₁_iff {k : ComplexMapExpr R K 1 nrparam ncparam} {f : K → K} :
    IsComplexMap₁ k rparams cparams f ↔ ∀ v, k.eval ![v] rparams cparams = f v := by
  simp only [IsComplexMap₁, IsComplexMap, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]; rfl

theorem RealMapExpr.Lemmas.isRealMap₁_iff {k : RealMapExpr R K 1 nrparam ncparam} {f : K → R} :
    IsRealMap₁ k rparams cparams f ↔ ∀ v, k.eval ![v] rparams cparams = f v := by
  simp only [IsRealMap₁, IsRealMap, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]; rfl

end NumLean
