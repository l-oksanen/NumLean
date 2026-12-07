/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.GuardedLoads

/-!
# The two specifications of the loads compared

For `Expr.GLoads` and `Stmt.GLoads` (`Machine/GuardedLoads.lean`):

* `Expr.Lemmas.gLoads_false`, `Stmt.Lemmas.gLoads_false`: without lazy guards, the loads that are performed are all
  the loads (`Expr.Loads`, `Stmt.Loads`);
* `Expr.Lemmas.gLoads_of_loads`, `Stmt.Lemmas.gLoads_of_loads`: what holds of every load holds of the loads that are
  performed, with lazy guards or without.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **Without lazy guards, the loads that are performed are all the loads** of the expression. -/
theorem Expr.Lemmas.gLoads_false {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S} {Γ : List Ty} (ρ : Env R Γ)
    {τ : Ty} (e : Expr S Γ τ) : e.GLoads false P c ρ ↔ e.Loads P c ρ := by
  induction e with
  | load b i ih => exact and_congr ih Iff.rfl
  | loadv b n i ih => exact and_congr ih Iff.rfl
  | and a b iha ihb | or a b iha ihb =>
    exact ⟨fun h => ⟨iha.mp h.1, ihb.mp (h.2 fun h => Bool.noConfusion h)⟩,
      fun h => ⟨iha.mpr h.1, fun _ => ihb.mpr h.2⟩⟩
  | select k a b ihk iha ihb =>
    exact ⟨fun h => ⟨ihk.mp h.1, iha.mp (h.2.1 fun h => Bool.noConfusion h), ihb.mp (h.2.2 fun h => Bool.noConfusion h)⟩,
      fun h => ⟨ihk.mpr h.1, fun _ => iha.mpr h.2.1, fun _ => ihb.mpr h.2.2⟩⟩
  | vofFn f ih => exact forall_congr' ih
  | call fn xs ih => exact forall_congr' ih
  | var _ | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _
  | litBool _ => exact Iff.rfl
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih => exact ih
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb
  | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb => exact and_congr iha ihb

/-- **What holds of every load of an expression holds of the loads that are performed**, with lazy guards or
without. -/
theorem Expr.Lemmas.gLoads_of_loads (lz : Bool) {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S}
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) : e.Loads P c ρ → e.GLoads lz P c ρ := by
  induction e with
  | load b i ih => intro h; exact ⟨ih h.1, h.2⟩
  | loadv b n i ih => intro h; exact ⟨ih h.1, h.2⟩
  | and a b iha ihb | or a b iha ihb => intro h; exact ⟨iha h.1, fun _ => ihb h.2⟩
  | select k a b ihk iha ihb => intro h; exact ⟨ihk h.1, fun _ => iha h.2.1, fun _ => ihb h.2.2⟩
  | vofFn f ih => intro h j; exact ih j (h j)
  | call fn xs ih => intro h j; exact ih j (h j)
  | var _ | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _
  | litBool _ => intro _; trivial
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih => intro h; exact ih h
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb
  | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩

/-- **Without lazy guards, the loads that the run of a statement performs are all its loads.** -/
theorem Stmt.Lemmas.gLoads_false {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S}
    {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)), s.GLoads false P c ρ ws ↔ s.Loads P c ρ ws := by
  induction s with
  | skip => intro _ _; exact Iff.rfl
  | seq a b iha ihb => intro ρ ws; exact and_congr (iha ρ ws) (ihb _ _)
  | assign v e => intro ρ ws; exact Expr.Lemmas.gLoads_false ρ e
  | setComp v k e => intro ρ ws; exact and_congr (Expr.Lemmas.gLoads_false ρ k) (Expr.Lemmas.gLoads_false ρ e)
  | letMut e rest ih => intro ρ ws; exact and_congr (Expr.Lemmas.gLoads_false ρ e) (ih _ _)
  | ite k t e iht ihe =>
    intro ρ ws
    refine and_congr (Expr.Lemmas.gLoads_false ρ k) ?_
    cases k.eval c ρ
    · exact ihe ρ ws
    · exact iht ρ ws
  | forRange lo hi body ih =>
    intro ρ ws
    exact and_congr (Expr.Lemmas.gLoads_false ρ lo) (and_congr (Expr.Lemmas.gLoads_false ρ hi)
      (forall_congr' fun j => forall_congr' fun _ => ih _ _))
  | store b i e => intro ρ ws; exact and_congr (Expr.Lemmas.gLoads_false ρ i) (Expr.Lemmas.gLoads_false ρ e)

/-- **What holds of every load of the run of a statement holds of the loads that are performed**, with lazy
guards or without. -/
theorem Stmt.Lemmas.gLoads_of_loads (lz : Bool) {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop}
    {c : Ctx R S} {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)), s.Loads P c ρ ws → s.GLoads lz P c ρ ws := by
  induction s with
  | skip => intro _ _ _; trivial
  | seq a b iha ihb => intro ρ ws h; exact ⟨iha ρ ws h.1, ihb _ _ h.2⟩
  | assign v e => intro ρ ws h; exact Expr.Lemmas.gLoads_of_loads lz ρ e h
  | setComp v k e =>
    intro ρ ws h; exact ⟨Expr.Lemmas.gLoads_of_loads lz ρ k h.1, Expr.Lemmas.gLoads_of_loads lz ρ e h.2⟩
  | letMut e rest ih => intro ρ ws h; exact ⟨Expr.Lemmas.gLoads_of_loads lz ρ e h.1, ih _ _ h.2⟩
  | ite k t e iht ihe =>
    intro ρ ws h
    refine ⟨Expr.Lemmas.gLoads_of_loads lz ρ k h.1, ?_⟩
    have h2 := h.2
    cases hk : k.eval c ρ with
    | true => rw [hk] at h2; exact iht ρ ws h2
    | false => rw [hk] at h2; exact ihe ρ ws h2
  | forRange lo hi body ih =>
    intro ρ ws h
    exact ⟨Expr.Lemmas.gLoads_of_loads lz ρ lo h.1, Expr.Lemmas.gLoads_of_loads lz ρ hi h.2.1,
      fun j hj => ih _ _ (h.2.2 j hj)⟩
  | store b i e =>
    intro ρ ws h; exact ⟨Expr.Lemmas.gLoads_of_loads lz ρ i h.1, Expr.Lemmas.gLoads_of_loads lz ρ e h.2⟩

end NumLean.KernelLang
