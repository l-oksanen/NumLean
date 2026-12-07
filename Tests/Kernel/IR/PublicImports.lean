/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.SubstLemmas
public import NumLean.Kernel.Run.SharedLemmas

/-!
# The substitution and the shared lemmas without an `Internal` import

This file imports the two public lemma files only (`IR/SubstLemmas.lean`, `Run/SharedLemmas.lean`) and names
the theorems that a user of the kernel language calls: it builds as long as they are reachable without an
`Internal/` module.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.PublicImports

open NumLean.KernelLang NumLean NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {Δ : List Ty} {σ : Subst S S' Δ} {c : Ctx R S} {c' : Ctx R S'} {δ : Env R Δ}

example (h : σ.Agree c c' δ) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    (e.subst σ).eval c' (Env.append ρ δ) = e.eval c ρ :=
  Expr.Lemmas.eval_subst h ρ e

example (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    (b.toAssign σ dst).eval c' δ = δ.set dst (b.eval c ()) :=
  Body.Lemmas.eval_toAssign_nil h dst b

example (h : σ.Agree c c' δ) {τ : Ty} (o : Var S'.outs τ) (b : Body S [] τ) :
    (b.toStore σ o).writes c' δ
      = (b.writes c ()).map σ.mapWrite ++ [{ target := o, idx := (c.gid : Int), val := b.eval c () }] :=
  Body.Lemmas.writes_toStore_nil h o b

example {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (x : τ.denote R) (ρ : Env R Γ) : (ρ.set v x).get v = x :=
  Env.Lemmas.get_set_self v x ρ

example := @Expr.Lemmas.loads_subst
example := @Expr.Lemmas.loads_substWith
example := @Body.Lemmas.loads_toAssign_nil
example := @Subst.Lemmas.agree_atItemOf
example := @Subst.Lemmas.posLoads_atItemOf
example := @Expr.Lemmas.eval_inst
example := @Var.Lemmas.eq_of_idx
example := @Env.Lemmas.get_set_ne
example := @Bufs.Lemmas.get_append_inr
example := @AnyBuf.Lemmas.read_ofTensor
example := @Prog.Lemmas.get_sh_step

end NumLean.Tests.KernelLang.PublicImports
