/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.MapExpr.Basic

/-!
# `MapExpr` evaluation lemmas

The `@[simp]` equations `MapExpr.Lemmas.eval_*` (each is `rfl`: they restate the clauses of
`MapExpr.eval`) and the characterisations `MapExpr.Lemmas.isMap₁_iff`, `isMap₂_iff` of `IsMap₁` and
`IsMap₂` by `![v]` and `![a, b]` inputs. They serve `Interface/MapExpr/Basic.lean`: the lemmas `simp` uses on
kernel trees.
-/

@[expose] public section

namespace NumLean

namespace MapExpr

variable {K : Type} [ROps K] {nvar nparam : Nat}

variable (vars : Fin nvar → K) (params : Fin nparam → K)

@[simp] theorem Lemmas.eval_var (i : Fin nvar) :
    (var i : MapExpr K nvar nparam).eval vars params = vars i := rfl

@[simp] theorem Lemmas.eval_param (i : Fin nparam) :
    (param i : MapExpr K nvar nparam).eval vars params = params i := rfl

@[simp] theorem Lemmas.eval_lit (c : K) :
    (lit c : MapExpr K nvar nparam).eval vars params = c := rfl

@[simp] theorem Lemmas.eval_add (a b : MapExpr K nvar nparam) :
    (a.add b).eval vars params = a.eval vars params + b.eval vars params := rfl

@[simp] theorem Lemmas.eval_sub (a b : MapExpr K nvar nparam) :
    (a.sub b).eval vars params = a.eval vars params - b.eval vars params := rfl

@[simp] theorem Lemmas.eval_mul (a b : MapExpr K nvar nparam) :
    (a.mul b).eval vars params = a.eval vars params * b.eval vars params := rfl

@[simp] theorem Lemmas.eval_div (a b : MapExpr K nvar nparam) :
    (a.div b).eval vars params = a.eval vars params / b.eval vars params := rfl

@[simp] theorem Lemmas.eval_neg (a : MapExpr K nvar nparam) :
    a.neg.eval vars params = -a.eval vars params := rfl

@[simp] theorem Lemmas.eval_abs (a : MapExpr K nvar nparam) :
    a.abs.eval vars params = ROps.abs (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_sqrt (a : MapExpr K nvar nparam) :
    a.sqrt.eval vars params = ROps.sqrt (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_exp (a : MapExpr K nvar nparam) :
    a.exp.eval vars params = ROps.exp (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_log (a : MapExpr K nvar nparam) :
    a.log.eval vars params = ROps.log (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_sin (a : MapExpr K nvar nparam) :
    a.sin.eval vars params = ROps.sin (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_cos (a : MapExpr K nvar nparam) :
    a.cos.eval vars params = ROps.cos (a.eval vars params) := rfl

@[simp] theorem Lemmas.eval_min (a b : MapExpr K nvar nparam) :
    (a.min b).eval vars params = ROps.min (a.eval vars params) (b.eval vars params) := rfl

@[simp] theorem Lemmas.eval_max (a b : MapExpr K nvar nparam) :
    (a.max b).eval vars params = ROps.max (a.eval vars params) (b.eval vars params) := rfl

@[simp] theorem Lemmas.eval_npow (n : Nat) (a : MapExpr K nvar nparam) :
    (a.npow n).eval vars params = a.eval vars params ^ n := rfl

variable {params}

theorem Lemmas.isMap₁_iff {k : MapExpr K 1 nparam} {f : K → K} :
    IsMap₁ k params f ↔ ∀ v, k.eval ![v] params = f v := by
  simp only [IsMap₁, IsMap, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]; rfl

theorem Lemmas.isMap₂_iff {k : MapExpr K 2 nparam} {f : K → K → K} :
    IsMap₂ k params f ↔ ∀ a b, k.eval ![a, b] params = f a b := by
  simp only [IsMap₂, IsMap, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]; rfl

end MapExpr

end NumLean
