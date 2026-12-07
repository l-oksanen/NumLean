/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Builtin
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The IR of every built-in evaluates to its definition

One `rfl` lemma per core name of `IR/Builtin.lean`, in the namespace `Expr.Lemmas`: `eval_gid`, `eval_len`,
`eval_sqrtVec`, `eval_expVec`, `eval_logVec`, `eval_sinVec`, `eval_cosVec`, `eval_absVec`, `eval_minInt`,
`eval_maxInt`, `eval_minVec`, `eval_maxVec`, `eval_real`, `eval_select`, `eval_vec`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Expr

variable {S : Sig} {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) {n m p : Nat}

theorem Lemmas.eval_gid : (Expr.gid : Expr S Γ .int).eval c ρ = Builtin.gid c := rfl

theorem Lemmas.eval_len {τ : Ty} (b : Var S.bufs τ) : (Expr.len b : Expr S Γ .int).eval c ρ = Builtin.len (c.bufs.get b) := rfl

theorem Lemmas.eval_sqrtVec {r : Rank} {s : Shape r} (a : Expr S Γ (.arr s)) :
    (Expr.vuna .sqrt a).eval c ρ = Builtin.sqrtVec (a.eval c ρ) := rfl
theorem Lemmas.eval_expVec {r : Rank} {s : Shape r} (a : Expr S Γ (.arr s)) :
    (Expr.vuna .exp a).eval c ρ = Builtin.expVec (a.eval c ρ) := rfl
theorem Lemmas.eval_logVec {r : Rank} {s : Shape r} (a : Expr S Γ (.arr s)) :
    (Expr.vuna .log a).eval c ρ = Builtin.logVec (a.eval c ρ) := rfl
theorem Lemmas.eval_sinVec {r : Rank} {s : Shape r} (a : Expr S Γ (.arr s)) :
    (Expr.vuna .sin a).eval c ρ = Builtin.sinVec (a.eval c ρ) := rfl
theorem Lemmas.eval_cosVec {r : Rank} {s : Shape r} (a : Expr S Γ (.arr s)) :
    (Expr.vuna .cos a).eval c ρ = Builtin.cosVec (a.eval c ρ) := rfl
theorem Lemmas.eval_absVec {r : Rank} {s : Shape r} (a : Expr S Γ (.arr s)) :
    (Expr.vuna .abs a).eval c ρ = Builtin.absVec (a.eval c ρ) := rfl

theorem Lemmas.eval_minInt (a b : Expr S Γ .int) :
    (Expr.ibin .min a b).eval c ρ = Builtin.minInt (a.eval c ρ) (b.eval c ρ) := rfl
theorem Lemmas.eval_maxInt (a b : Expr S Γ .int) :
    (Expr.ibin .max a b).eval c ρ = Builtin.maxInt (a.eval c ρ) (b.eval c ρ) := rfl
theorem Lemmas.eval_minVec {r : Rank} {s : Shape r} (a b : Expr S Γ (.arr s)) :
    (Expr.vbin .min a b).eval c ρ = Builtin.minVec (a.eval c ρ) (b.eval c ρ) := rfl
theorem Lemmas.eval_maxVec {r : Rank} {s : Shape r} (a b : Expr S Γ (.arr s)) :
    (Expr.vbin .max a b).eval c ρ = Builtin.maxVec (a.eval c ρ) (b.eval c ρ) := rfl

theorem Lemmas.eval_real (a : Expr S Γ .int) : (Expr.toReal a).eval c ρ = (Builtin.real (a.eval c ρ) : R) := rfl

theorem Lemmas.eval_select {τ : Ty} (k : Expr S Γ .bool) (a b : Expr S Γ τ) :
    (Expr.select k a b).eval c ρ = Builtin.select (k.eval c ρ) (a.eval c ρ) (b.eval c ρ) := rfl

theorem Lemmas.eval_vec {r : Rank} {s : Shape r} (f : Fin s.numel → Expr S Γ .real) :
    (Expr.vofFn f).eval c ρ = Builtin.vec fun j => (f j).eval c ρ := rfl

end Expr

end NumLean.KernelLang
