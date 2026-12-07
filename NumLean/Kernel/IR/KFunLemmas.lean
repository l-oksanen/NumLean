/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.KFun
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Lemmas about primitives and kernel functions

* `EArgs.Lemmas.ofFn_toFn`: a tuple of arguments built from its components is the tuple;
* `Prim.Lemmas.eval_call`: a call of a primitive evaluates to its meaning on the values of the arguments.

`Vars.Lemmas.eval_exprs` is a proof obligation of `KFun.ofExpr` and is in `IR/KFun.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

theorem EArgs.Lemmas.ofFn_toFn {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}
    {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) : {ts : List Ty} → (xs : EArgs S Γ ts) →
    Env.ofFn ts (fun i => (xs.toFn i).eval c ρ) = xs.eval c ρ
  | [], _ => rfl
  | _ :: _, xs => by
    show (_, Env.ofFn _ _) = (_, _)
    congr 1
    exact EArgs.Lemmas.ofFn_toFn c ρ xs.2

/-- A call of a primitive evaluates to its specification, in every model. -/
theorem Prim.Lemmas.eval_call {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}
    {Γ : List Ty} {args : List Ty} {ret : Ty} (f : Prim args ret) (c : Ctx R S) (ρ : Env R Γ)
    (xs : EArgs S Γ args) : (f.call xs).eval c ρ = f.spec (xs.eval c ρ) := by
  show f.spec (Env.ofFn _ _) = _
  rw [EArgs.Lemmas.ofFn_toFn]

end NumLean.KernelLang
