/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Subst
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Proofs: substitution does not change the meaning

The proofs of the theorems that `IR/SubstLemmas.lean` states. The one induction over expressions is about
`Expr.substWith` (`eval_substWith`, `loads_substWith`, `mem_loadBufs_substWith`); `Expr.rename`, `Expr.inst` and
`Expr.subst` are instances of it. The inductions over statements and bodies are about `Stmt.subst`,
`Body.toAssign` and `Body.toStore`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {Δ : List Ty}

/-! ### The traversal of an expression -/

theorem Expr.Internal.eval_substWith {c : Ctx R S} {c' : Ctx R S'} {Γ Γ' : List Ty}
    {var : {τ : Ty} → Var Γ τ → Expr S' Γ' τ} {σ : Subst S S' Γ'} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (hvar : ∀ {τ : Ty} (v : Var Γ τ), (var v).eval c' ρ' = ρ.get v) (h : σ.Agree c c' ρ') {τ : Ty}
    (e : Expr S Γ τ) : (e.substWith var σ).eval c' ρ' = e.eval c ρ := by
  induction e <;> simp only [Expr.substWith, Expr.eval, h.param, h.buf, h.gid, h.gaxis, h.odim, *]

theorem Expr.Internal.loads_substWith {c : Ctx R S} {c' : Ctx R S'} {Γ Γ' : List Ty}
    {var : {τ : Ty} → Var Γ τ → Expr S' Γ' τ} {σ : Subst S S' Γ'} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (hvar : ∀ {τ : Ty} (v : Var Γ τ), (var v).eval c' ρ' = ρ.get v) (h : σ.Agree c c' ρ')
    {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {P' : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop}
    (hP : ∀ {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int), P b i → P' (σ.buf b) i)
    (hvarL : ∀ {τ : Ty} (v : Var Γ τ), (var v).Loads P' c' ρ')
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).Loads P' c' ρ') (hpos : σ.PosLoads P' c' ρ')
    {τ : Ty} (e : Expr S Γ τ) : e.Loads P c ρ → (e.substWith var σ).Loads P' c' ρ' := by
  induction e with
  | var v => intro _; exact hvarL v
  | param v => intro _; exact hparam v
  | gid => intro _; exact hpos.1
  | gaxis r k => intro _; exact hpos.2.1 r k
  | odim k => intro _; exact hpos.2.2 k
  | len _ | dim _ _ | litInt _ | litNat _ | litSci _ _ _ | litBool _ => intro _; trivial
  | load b i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.substWith, Expr.Loads, Expr.Internal.eval_substWith hvar h]
    exact ⟨ih hl.1, hP b _ hl.2⟩
  | loadv b n i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.substWith, Expr.Loads, Expr.Internal.eval_substWith hvar h]
    exact ⟨ih hl.1, fun k => hP b _ (hl.2 k)⟩
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substWith, Expr.Loads]; exact ih hl
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb | and a b iha ihb
  | or a b iha ihb | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substWith, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | select k a b ihk iha ihb =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.substWith, Expr.Loads]
    exact ⟨ihk hl.1, iha hl.2.1, ihb hl.2.2⟩
  | vofFn g ih | call _ g ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.substWith, Expr.Loads]
    exact fun j => ih j (hl j)

theorem Expr.Internal.mem_loadBufs_substWith {Γ Γ' : List Ty} (var : {τ : Ty} → Var Γ τ → Expr S' Γ' τ)
    (σ : Subst S S' Γ') (L : List Nat) (hvar : ∀ {τ : Ty} (v : Var Γ τ), ∀ b ∈ (var v).loadBufs, b ∈ L)
    (hσ : σ.LoadsIn L) {τ : Ty} (e : Expr S Γ τ)
    (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), b.idx ∈ e.loadBufs → (σ.buf b).idx ∈ L) :
    ∀ b ∈ (e.substWith var σ).loadBufs, b ∈ L := by
  induction e with
  | var v => exact hvar v
  | param v => exact hσ.1 v
  | gid => exact hσ.2.1
  | gaxis r k => exact hσ.2.2.1 r k
  | odim k => exact hσ.2.2.2 k
  | len _ | dim _ _ | litInt _ | litNat _ | litSci _ _ _ | litBool _ =>
    intro b hb; simp only [Expr.substWith, Expr.loadBufs, List.not_mem_nil] at hb
  | load b' i ih | loadv b' _ i ih =>
    intro b hb
    simp only [Expr.substWith, Expr.loadBufs, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hbuf b' List.mem_cons_self
    · exact ih (fun b'' h => hbuf b'' (List.mem_cons_of_mem _ h)) b hb
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih =>
    intro b hb; exact ih hbuf b hb
  | rbin _ x y ihx ihy | ibin _ x y ihx ihy | rcmp _ x y ihx ihy | icmp _ x y ihx ihy | and x y ihx ihy
  | or x y ihx ihy | vbin _ x y ihx ihy | dot x y ihx ihy | comp x y ihx ihy =>
    intro b hb
    simp only [Expr.substWith, Expr.loadBufs, List.mem_append] at hb
    rcases hb with hb | hb
    · exact ihx (fun b'' h => hbuf b'' (List.mem_append_left _ h)) b hb
    · exact ihy (fun b'' h => hbuf b'' (List.mem_append_right _ h)) b hb
  | select k x y ihk ihx ihy =>
    intro b hb
    simp only [Expr.substWith, Expr.loadBufs, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact ihk (fun b'' h => hbuf b'' (List.mem_append_left _ (List.mem_append_left _ h))) b hb
    · exact ihx (fun b'' h => hbuf b'' (List.mem_append_left _ (List.mem_append_right _ h))) b hb
    · exact ihy (fun b'' h => hbuf b'' (List.mem_append_right _ h)) b hb
  | vofFn g ih | call _ g ih =>
    intro b hb
    simp only [Expr.substWith, Expr.loadBufs, List.mem_flatMap] at hb
    obtain ⟨j, hj, hb⟩ := hb
    exact ih j (fun b'' h => hbuf b'' (List.mem_flatMap.mpr ⟨j, hj, h⟩)) b hb

/-! ### The substitution behind further locals -/

variable {c : Ctx R S} {c' : Ctx R S'} {δ : Env R Δ} {σ : Subst S S' Δ}

theorem Subst.Internal.agree_id (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) : (Subst.id S Γ).Agree c c ρ where
  param _ := rfl
  buf _ := rfl
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

theorem Expr.Internal.eval_rename {Γ Γ' : List Ty} {r : {τ : Ty} → Var Γ τ → Var Γ' τ} {ρ : Env R Γ}
    {ρ' : Env R Γ'} (h : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (r v) = ρ.get v) {τ : Ty} (e : Expr S Γ τ) :
    (e.rename r).eval c ρ' = e.eval c ρ :=
  Expr.Internal.eval_substWith (var := fun v => .var (r v)) h (Subst.Internal.agree_id c ρ') e

theorem Expr.Internal.loads_rename {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {Γ Γ' : List Ty}
    {r : {τ : Ty} → Var Γ τ → Var Γ' τ} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (h : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (r v) = ρ.get v) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.rename r).Loads P c ρ' :=
  Expr.Internal.loads_substWith (var := fun v => .var (r v)) h (Subst.Internal.agree_id c ρ') (fun _ _ hb => hb) (fun _ => trivial)
    (fun _ => trivial) ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩ e

theorem Expr.Internal.mem_loadBufs_rename {Γ Γ' : List Ty} (r : {τ : Ty} → Var Γ τ → Var Γ' τ) {τ : Ty}
    (e : Expr S Γ τ) : ∀ b ∈ (e.rename r).loadBufs, b ∈ e.loadBufs :=
  Expr.Internal.mem_loadBufs_substWith (fun v => .var (r v)) (Subst.id S Γ') e.loadBufs
    (fun _ _ hb => by simp [Expr.loadBufs] at hb)
    ⟨fun _ _ hb => by simp [Subst.id, Expr.loadBufs] at hb, fun _ hb => by simp [Subst.id, Expr.loadBufs] at hb,
      fun _ _ _ hb => by simp [Subst.id, Expr.loadBufs] at hb, fun _ _ hb => by simp [Subst.id, Expr.loadBufs] at hb⟩ e
    (fun _ hb => hb)

theorem Subst.Internal.agree_under (h : σ.Agree c c' δ) {Γ : List Ty} (ρ : Env R Γ) :
    (σ.under Γ).Agree c c' (Env.append ρ δ) where
  param v := (Expr.Internal.eval_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _).trans (h.param v)
  buf := h.buf
  gid := (Expr.Internal.eval_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _).trans h.gid
  gaxis r k := (Expr.Internal.eval_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _).trans (h.gaxis r k)
  odim k := (Expr.Internal.eval_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _).trans (h.odim k)

theorem Subst.Internal.posLoads_under {P : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop}
    (hpos : σ.PosLoads P c' δ) {Γ : List Ty} (ρ : Env R Γ) : (σ.under Γ).PosLoads P c' (Env.append ρ δ) :=
  ⟨Expr.Internal.loads_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _ hpos.1,
    fun r k => Expr.Internal.loads_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _ (hpos.2.1 r k),
    fun k => Expr.Internal.loads_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _ (hpos.2.2 k)⟩

/-! ### Substituted expressions -/

theorem Expr.Internal.eval_subst (h : σ.Agree c c' δ) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    (e.subst σ).eval c' (Env.append ρ δ) = e.eval c ρ :=
  Expr.Internal.eval_substWith (var := fun v => .var (Var.inl v)) (ρ := ρ) (ρ' := Env.append ρ δ) (c := c) (c' := c')
    (fun v => Env.Lemmas.get_append_inl v ρ δ) (Subst.Internal.agree_under h ρ) e

theorem Expr.Internal.loads_subst (h : σ.Agree c c' δ)
    {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {P' : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop}
    (hP : ∀ {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int), P b i → P' (σ.buf b) i)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).Loads P' c' δ) (hpos : σ.PosLoads P' c' δ)
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.subst σ).Loads P' c' (Env.append ρ δ) :=
  Expr.Internal.loads_substWith (var := fun v => .var (Var.inl v)) (ρ := ρ) (ρ' := Env.append ρ δ) (c := c) (c' := c')
    (fun v => Env.Lemmas.get_append_inl v ρ δ) (Subst.Internal.agree_under h ρ)
    hP (fun _ => trivial)
    (fun v => Expr.Internal.loads_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _ (hparam v))
    (Subst.Internal.posLoads_under hpos ρ) e

theorem Expr.Internal.mem_loadBufs_subst (σ : Subst S S' Δ) (L : List Nat) (hσ : σ.LoadsIn L) {Γ : List Ty}
    {τ : Ty} (e : Expr S Γ τ) (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), b.idx ∈ e.loadBufs → (σ.buf b).idx ∈ L) :
    ∀ b ∈ (e.subst σ).loadBufs, b ∈ L :=
  Expr.Internal.mem_loadBufs_substWith (fun v => .var (Var.inl v)) (σ.under Γ) L
    (fun _ _ hb => by simp [Expr.loadBufs] at hb)
    ⟨fun v b hb => hσ.1 v b (Expr.Internal.mem_loadBufs_rename _ _ b hb),
      fun b hb => hσ.2.1 b (Expr.Internal.mem_loadBufs_rename _ _ b hb),
      fun r k b hb => hσ.2.2.1 r k b (Expr.Internal.mem_loadBufs_rename _ _ b hb),
      fun k b hb => hσ.2.2.2 k b (Expr.Internal.mem_loadBufs_rename _ _ b hb)⟩ e hbuf

/-! ### Substituted statements -/

theorem Stmt.Internal.eval_subst (h : σ.Agree c c' δ) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ ρ : Env R Γ, (s.subst σ).eval c' (Env.append ρ δ) = Env.append (s.eval c ρ) δ := by
  induction s with
  | skip => intro ρ; rfl
  | seq a b iha ihb => intro ρ; simp only [Stmt.subst, Stmt.eval, iha, ihb]
  | assign v e =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Internal.eval_subst h, Env.Lemmas.set_append_inl]
  | setComp v k e =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Internal.eval_subst h, Env.Lemmas.get_append_inl,
      Env.Lemmas.set_append_inl]
  | letMut e rest ih =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Internal.eval_subst h]
    exact congrArg Prod.snd (ih (e.eval c ρ, ρ))
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Internal.eval_subst h, iht, ihe]
    cases k.eval c ρ <;> rfl
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Internal.eval_subst h]
    exact (NumLean.KernelLang.Lemmas.forLoop_map (fun ρ : Env R _ => Env.append ρ δ)
      (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat) (fun i ρ => (body.eval c (i, ρ)).2)
      (fun i ρ' => ((body.subst σ).eval c' (i, ρ')).2)
      (fun i ρ => (congrArg Prod.snd (ih (i, ρ))).symm) ρ).symm
  | store b i e => intro ρ; rfl

theorem Stmt.Internal.writes_subst (h : σ.Agree c c' δ) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ ρ : Env R Γ, (s.subst σ).writes c' (Env.append ρ δ) = (s.writes c ρ).map σ.mapWrite := by
  induction s with
  | skip => intro ρ; rfl
  | seq a b iha ihb =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, iha, ihb, Stmt.Internal.eval_subst h, List.map_append]
  | assign v e => intro ρ; rfl
  | setComp v k e => intro ρ; rfl
  | letMut e rest ih =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, Expr.Internal.eval_subst h]
    exact ih (e.eval c ρ, ρ)
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, Expr.Internal.eval_subst h, iht, ihe]
    cases k.eval c ρ <;> rfl
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, Expr.Internal.eval_subst h]
    have key := NumLean.KernelLang.Lemmas.forLoop_map
      (fun st : Env R _ × List (Write R S.outs) => (Env.append st.1 δ, st.2.map σ.mapWrite))
      (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat)
      (fun i (st : Env R _ × List (Write R S.outs)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
      (fun i (st : Env R _ × List (Write R S'.outs)) =>
        (((body.subst σ).eval c' (i, st.1)).2, st.2 ++ (body.subst σ).writes c' (i, st.1)))
      (fun i st => by
        have e1 := congrArg Prod.snd (Stmt.Internal.eval_subst h body (i, st.1))
        have e2 := ih (i, st.1)
        exact Prod.ext e1.symm (by rw [List.map_append]; exact congrArg (_ ++ ·) e2.symm)) (ρ, [])
    exact (congrArg Prod.snd key).symm
  | store b i e =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, Expr.Internal.eval_subst h, Subst.mapWrite, List.map]

theorem Stmt.Internal.loop_states_subst (h : σ.Agree c c' δ) {Γ : List Ty} (body : Stmt S (.int :: Γ)) (lo : Int)
    (n : Nat) (ρ : Env R Γ) :
    forLoop lo n
        (fun i (st : Env R (Γ ++ Δ) × List (Write R S'.outs)) =>
          (((body.subst σ).eval c' (i, st.1)).2, st.2 ++ (body.subst σ).writes c' (i, st.1)))
        (Env.append ρ δ, [])
      = ((fun st : Env R Γ × List (Write R S.outs) => (Env.append st.1 δ, st.2.map σ.mapWrite))
          (forLoop lo n
            (fun i (st : Env R Γ × List (Write R S.outs)) =>
              ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
            (ρ, []))) :=
  (NumLean.KernelLang.Lemmas.forLoop_map
    (fun st : Env R Γ × List (Write R S.outs) => (Env.append st.1 δ, st.2.map σ.mapWrite)) lo n
    (fun i (st : Env R Γ × List (Write R S.outs)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
    (fun i (st : Env R (Γ ++ Δ) × List (Write R S'.outs)) =>
      (((body.subst σ).eval c' (i, st.1)).2, st.2 ++ (body.subst σ).writes c' (i, st.1)))
    (fun i st => by
      have e1 := congrArg Prod.snd (Stmt.Internal.eval_subst h body (i, st.1))
      have e2 := Stmt.Internal.writes_subst h body (i, st.1)
      exact Prod.ext e1.symm (by rw [List.map_append]; exact congrArg (_ ++ ·) e2.symm)) (ρ, [])).symm

theorem Stmt.Internal.loads_subst (h : σ.Agree c c' δ)
    {P : List (Write R S.outs) → {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P ws b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)),
      s.Loads P c ρ ws → (s.subst σ).Loads P' c' (Env.append ρ δ) (ws0 ++ ws.map σ.mapWrite) := by
  have he : ∀ (ws : List (Write R S.outs)) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ),
      e.Loads (P ws) c ρ → (e.subst σ).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' (Env.append ρ δ) :=
    fun ws _ ρ _ e => Expr.Internal.loads_subst h (hP ws) (hparam ws) (hpos ws) ρ e
  induction s with
  | skip => intro ρ ws _; trivial
  | seq a b iha ihb =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.subst, Stmt.Loads, Stmt.Internal.eval_subst h, Stmt.Internal.writes_subst h,
      List.append_assoc, ← List.map_append]
    exact ⟨iha ρ ws hl.1, ihb _ _ hl.2⟩
  | assign v e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.subst, Stmt.Loads]
    exact he ws ρ e hl
  | setComp v k e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.subst, Stmt.Loads]
    exact ⟨he ws ρ k hl.1, he ws ρ e hl.2⟩
  | letMut e rest ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.subst, Stmt.Loads, Expr.Internal.eval_subst h]
    exact ⟨he ws ρ e hl.1, ih (e.eval c ρ, ρ) ws hl.2⟩
  | ite k t e iht ihe =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.subst, Stmt.Loads, Expr.Internal.eval_subst h]
    refine ⟨he ws ρ k hl.1, ?_⟩
    have hl2 := hl.2
    cases hk : k.eval c ρ with
    | true => rw [hk] at hl2; exact iht ρ ws hl2
    | false => rw [hk] at hl2; exact ihe ρ ws hl2
  | forRange lo hi body ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    obtain ⟨hlo, hhi, hbody⟩ := hl
    simp only [Stmt.subst, Stmt.Loads, Expr.Internal.eval_subst h]
    refine ⟨he ws ρ lo hlo, he ws ρ hi hhi, fun j hj => ?_⟩
    rw [Stmt.Internal.loop_states_subst h body (lo.eval c ρ) j ρ]
    simp only [List.append_assoc, ← List.map_append]
    exact ih _ _ (hbody j hj)
  | store b i e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.subst, Stmt.Loads]
    exact ⟨he ws ρ i hl.1, he ws ρ e hl.2⟩

/-! ### Bodies that assign or store their result -/

theorem Body.Internal.eval_toAssign (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) {Γ : List Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, (b.toAssign σ dst).eval c' (Env.append ρ δ)
      = Env.append (b.locals c ρ) (δ.set dst (b.eval c ρ)) := by
  induction b with
  | ret e =>
    intro ρ
    simp only [Body.toAssign, Stmt.eval, Body.locals, Body.eval, Expr.Internal.eval_subst h,
      Env.Lemmas.set_append_inr]
  | letMut e rest ih =>
    intro ρ
    simp only [Body.toAssign, Stmt.eval, Body.locals, Body.eval, Expr.Internal.eval_subst h]
    exact congrArg Prod.snd (ih dst (e.eval c ρ, ρ))
  | seq s rest ih =>
    intro ρ
    simp only [Body.toAssign, Stmt.eval, Body.locals, Body.eval, Stmt.Internal.eval_subst h, ih]

theorem Body.Internal.writes_toAssign (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) {Γ : List Ty}
    (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, (b.toAssign σ dst).writes c' (Env.append ρ δ) = (b.writes c ρ).map σ.mapWrite := by
  induction b with
  | ret e => intro ρ; rfl
  | letMut e rest ih =>
    intro ρ
    simp only [Body.toAssign, Stmt.writes, Body.writes, Expr.Internal.eval_subst h]
    exact ih dst (e.eval c ρ, ρ)
  | seq s rest ih =>
    intro ρ
    simp only [Body.toAssign, Stmt.writes, Body.writes, Stmt.Internal.eval_subst h,
      Stmt.Internal.writes_subst h, ih, List.map_append]

theorem Body.Internal.writes_toStore (h : σ.Agree c c' δ) {τ : Ty} (o : Var S'.outs τ) {Γ : List Ty}
    (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, (b.toStore σ o).writes c' (Env.append ρ δ)
      = (b.writes c ρ).map σ.mapWrite ++ [{ target := o, idx := (c.gid : Int), val := b.eval c ρ }] := by
  induction b with
  | ret e =>
    intro ρ
    simp only [Body.toStore, Stmt.writes, Body.writes, Body.eval, Expr.Internal.eval_subst h,
      (Subst.Internal.agree_under h ρ).gid, List.map_nil, List.nil_append]
  | letMut e rest ih =>
    intro ρ
    simp only [Body.toStore, Stmt.writes, Body.writes, Body.eval, Expr.Internal.eval_subst h]
    exact ih o (e.eval c ρ, ρ)
  | seq s rest ih =>
    intro ρ
    simp only [Body.toStore, Stmt.writes, Body.writes, Body.eval, Stmt.Internal.eval_subst h,
      Stmt.Internal.writes_subst h, ih, List.map_append, List.append_assoc]

/-- The hypotheses of the loads of a body after the stores `ws0`, as the hypotheses of one of its expressions. -/
theorem Body.Internal.loads_expr (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.subst σ).Loads (P' ws0) c' (Env.append ρ δ) := by
  refine Expr.Internal.loads_subst h (P' := P' ws0) (fun b i hb => ?_) (fun v => ?_) ?_ ρ e
  · simpa only [List.map_nil, List.append_nil] using hP [] b i hb
  · simpa only [List.map_nil, List.append_nil] using hparam [] v
  · simpa only [List.map_nil, List.append_nil] using hpos []

/-- The hypotheses of the loads of a body after the stores `ws0`, for the rest of the body after the statement
`s`. -/
theorem Body.Internal.loads_shift {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (wsS : List (Write R S.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ) :
    (∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' ((ws0 ++ wsS.map σ.mapWrite) ++ ws.map σ.mapWrite) (σ.buf b) i) ∧
    (∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' ((ws0 ++ wsS.map σ.mapWrite) ++ ws.map σ.mapWrite)) c' δ) ∧
    (∀ ws : List (Write R S.outs), σ.PosLoads (P' ((ws0 ++ wsS.map σ.mapWrite) ++ ws.map σ.mapWrite)) c' δ) := by
  refine ⟨fun ws _ b i hb => ?_, fun ws _ v => ?_, fun ws => ?_⟩
  · simpa only [List.map_append, List.append_assoc] using hP (wsS ++ ws) b i hb
  · simpa only [List.map_append, List.append_assoc] using hparam (wsS ++ ws) v
  · simpa only [List.map_append, List.append_assoc] using hpos (wsS ++ ws)

theorem Body.Internal.loads_toAssign (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {τ : Ty} (dst : Var Δ τ) {Γ : List Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, b.Loads P c ρ → (b.toAssign σ dst).Loads P' c' (Env.append ρ δ) ws0 := by
  induction b generalizing ws0 with
  | ret e =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toAssign, Stmt.Loads]
    exact Body.Internal.loads_expr h ws0 hP hparam hpos ρ e hl
  | letMut e rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toAssign, Stmt.Loads, Expr.Internal.eval_subst h]
    exact ⟨Body.Internal.loads_expr h ws0 hP hparam hpos ρ e hl.1, ih ws0 hP hparam hpos dst (e.eval c ρ, ρ) hl.2⟩
  | seq s rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toAssign, Stmt.Loads, Stmt.Internal.eval_subst h, Stmt.Internal.writes_subst h]
    refine ⟨?_, ?_⟩
    · have key := Stmt.Internal.loads_subst h (P := fun _ => P) (P' := P') ws0 hP hparam hpos s ρ [] hl.1
      simpa only [List.map_nil, List.append_nil] using key
    · obtain ⟨h1, h2, h3⟩ := Body.Internal.loads_shift ws0 (s.writes c ρ) hP hparam hpos
      exact ih _ h1 h2 h3 dst _ hl.2

theorem Body.Internal.loads_toStore (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {τ : Ty} (o : Var S'.outs τ) {Γ : List Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, b.Loads P c ρ → (b.toStore σ o).Loads P' c' (Env.append ρ δ) ws0 := by
  induction b generalizing ws0 with
  | ret e =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toStore, Stmt.Loads]
    have hp := hpos []
    simp only [List.map_nil, List.append_nil] at hp
    exact ⟨(Subst.Internal.posLoads_under hp ρ).1, Body.Internal.loads_expr h ws0 hP hparam hpos ρ e hl⟩
  | letMut e rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toStore, Stmt.Loads, Expr.Internal.eval_subst h]
    exact ⟨Body.Internal.loads_expr h ws0 hP hparam hpos ρ e hl.1, ih ws0 hP hparam hpos o (e.eval c ρ, ρ) hl.2⟩
  | seq s rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toStore, Stmt.Loads, Stmt.Internal.eval_subst h, Stmt.Internal.writes_subst h]
    refine ⟨?_, ?_⟩
    · have key := Stmt.Internal.loads_subst h (P := fun _ => P) (P' := P') ws0 hP hparam hpos s ρ [] hl.1
      simpa only [List.map_nil, List.append_nil] using key
    · obtain ⟨h1, h2, h3⟩ := Body.Internal.loads_shift ws0 (s.writes c ρ) hP hparam hpos
      exact ih _ h1 h2 h3 o _ hl.2

/-! ### A tree at an item of a launch with given extents -/

theorem Expr.Internal.eval_axisStrideOf {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (od : Nat → Expr S Γ .int)
    (dims : List Nat) (ho : ∀ k : Nat, (od k).eval c ρ = ((dims.getD k 1 : Nat) : Int)) (r k : Nat) :
    (Expr.axisStrideOf od r k).eval c ρ = ((axisStride dims r k : Nat) : Int) := by
  have key : ∀ (l : List Nat) (acc : Expr S Γ .int) (A : Nat), acc.eval c ρ = (A : Int) →
      (l.foldl (fun acc l => Expr.ibin .mul acc (od l)) acc).eval c ρ
        = ((l.foldl (fun acc l => acc * dims.getD l 1) A : Nat) : Int) := by
    intro l
    induction l with
    | nil => intro acc A h; exact h
    | cons a l ih =>
      intro acc A h
      refine ih _ _ ?_
      simp only [Expr.eval, IBin.eval, h, ho]
      push_cast
      rfl
  exact key _ _ 1 rfl

theorem Expr.Internal.eval_gaxisOf {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (g : Expr S Γ .int)
    (od : Nat → Expr S Γ .int) (i : Nat) (dims : List Nat) (hg : g.eval c ρ = (i : Int))
    (ho : ∀ k : Nat, (od k).eval c ρ = ((dims.getD k 1 : Nat) : Int)) (r k : Nat) :
    (Expr.gaxisOf g od r k).eval c ρ = ((axisIndex dims i r k : Nat) : Int) := by
  unfold Expr.gaxisOf axisIndex
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk]
    simp only [Expr.eval, IBin.eval, hg, Expr.Internal.eval_axisStrideOf c ρ od dims ho]
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    norm_cast
  · rw [ite_eq_right hk, ite_eq_right hk]
    simp only [Expr.eval, IBin.eval, hg, ho, Expr.Internal.eval_axisStrideOf c ρ od dims ho]
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    norm_cast

theorem Expr.Internal.loads_axisStrideOf {Γ : List Ty} (P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop)
    (c : Ctx R S) (ρ : Env R Γ) (od : Nat → Expr S Γ .int) (ho : ∀ k : Nat, (od k).Loads P c ρ) (r k : Nat) :
    (Expr.axisStrideOf od r k).Loads P c ρ := by
  have key : ∀ (l : List Nat) (acc : Expr S Γ .int), acc.Loads P c ρ →
      (l.foldl (fun acc l => Expr.ibin .mul acc (od l)) acc).Loads P c ρ := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a l ih => intro acc h; exact ih _ ⟨h, ho a⟩
  exact key _ _ trivial

theorem Expr.Internal.loads_gaxisOf {Γ : List Ty} (P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop) (c : Ctx R S)
    (ρ : Env R Γ) (g : Expr S Γ .int) (od : Nat → Expr S Γ .int) (hg : g.Loads P c ρ)
    (ho : ∀ k : Nat, (od k).Loads P c ρ) (r k : Nat) : (Expr.gaxisOf g od r k).Loads P c ρ := by
  unfold Expr.gaxisOf
  split
  · exact ⟨hg, Expr.Internal.loads_axisStrideOf P c ρ od ho r k⟩
  · exact ⟨⟨hg, Expr.Internal.loads_axisStrideOf P c ρ od ho r k⟩, ho k⟩

end NumLean.KernelLang
