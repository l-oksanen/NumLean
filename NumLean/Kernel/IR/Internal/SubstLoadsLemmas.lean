module

public import NumLean.Kernel.IR.Internal.SubstLemmas
public import NumLean.Kernel.IR.LoadsLemmas

/-!
# The loads of a substituted tree

The loads of a substituted tree are the loads of the tree, through the renaming of the buffers, and the loads of
the expressions that the parameters were replaced by. For contexts and outer locals that agree along a
substitution `σ` (`Subst.Agree σ c c' δ`):

* `Expr.Lemmas.loads_rename`: an expression with renamed locals evaluates the loads of the original;
* `Expr.Lemmas.loads_subst`: when the condition `P` of a load implies the condition `P'` of the renamed buffer,
  and the loads of every `σ.param v` satisfy `P'`, the loads of `e.subst σ` satisfy `P'` when those of `e`
  satisfy `P`;
* `Stmt.Lemmas.loop_states_subst`: the locals and the stores after some iterations of a substituted loop are the
  ones of the original loop, with the outer locals appended and the stores renamed;
* `Stmt.Lemmas.loads_subst`: the same for a statement, where the conditions depend on the stores issued before
  the load: the substituted statement runs after the stores `ws0`, and its own stores are the renamed stores of
  the original;
* `Body.Lemmas.loads_toAssign`, `Body.Lemmas.loads_toAssign_nil`: the same for the statement of a body that
  assigns its result. The condition of a body does not depend on the stores, the one of the statement does.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {Δ : List Ty} {σ : Subst S S' Δ} {c : Ctx R S} {c' : Ctx R S'} {δ : Env R Δ}

/-- An expression with renamed locals evaluates the loads of the original, on locals in which every renamed
variable has the value of the original one. -/
theorem Expr.Lemmas.loads_rename {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {Γ Γ' : List Ty}
    {r : {τ : Ty} → Var Γ τ → Var Γ' τ} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (h : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (r v) = ρ.get v) {τ : Ty} (e : Expr S Γ τ) :
    (e.rename r).Loads P c ρ' ↔ e.Loads P c ρ := by
  induction e <;> simp only [Expr.rename, Expr.Loads, Expr.Lemmas.eval_rename h, *]

/-- **The loads of a substituted expression satisfy `P'`** when the loads of the original satisfy `P`, a load
that satisfies `P` satisfies `P'` on the renamed buffer, and the loads of the expression of every parameter
satisfy `P'`. -/
theorem Expr.Lemmas.loads_subst (h : σ.Agree c c' δ)
    {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {P' : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop}
    (hP : ∀ {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int), P b i → P' (σ.buf b) i)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).Loads P' c' δ)
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.subst σ).Loads P' c' (Env.append ρ δ) := by
  induction e with
  | var v => intro _; trivial
  | param v =>
    intro _
    simp only [Expr.subst]
    exact (Expr.Lemmas.loads_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _).2 (hparam v)
  | gid => intro _; trivial
  | len b => intro _; trivial
  | dim b k => intro _; trivial
  | odim k => intro _; trivial
  | gaxis r k => intro _; trivial
  | litInt n => intro _; trivial
  | litNat n => intro _; trivial
  | litSci m s e => intro _; trivial
  | litBool b => intro _; trivial
  | load b i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.subst, Expr.Loads, Expr.Lemmas.eval_subst h]
    exact ⟨ih hl.1, hP b _ hl.2⟩
  | loadv b n i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.subst, Expr.Loads, Expr.Lemmas.eval_subst h]
    exact ⟨ih hl.1, fun k => hP b _ (hl.2 k)⟩
  | runa op a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ih hl
  | ineg a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ih hl
  | not a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ih hl
  | toReal a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ih hl
  | vconst a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ih hl
  | vuna op a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ih hl
  | rbin op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | ibin op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | rcmp op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | icmp op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | and a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | or a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | vbin op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | dot a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | comp a k iha ihk =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.subst, Expr.Loads]; exact ⟨iha hl.1, ihk hl.2⟩
  | select k a b ihk iha ihb =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.subst, Expr.Loads]
    exact ⟨ihk hl.1, iha hl.2.1, ihb hl.2.2⟩
  | vofFn f ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.subst, Expr.Loads]
    exact fun j => ih j (hl j)
  | call fn xs ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.subst, Expr.Loads]
    exact fun j => ih j (hl j)

/-- The locals and the stores after `n` iterations of a substituted loop body are the locals of the original loop
with the outer locals appended, and the stores of the original loop renamed. -/
theorem Stmt.Lemmas.loop_states_subst (h : σ.Agree c c' δ) {Γ : List Ty} (body : Stmt S (.int :: Γ)) (lo : Int)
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
      have e1 := congrArg Prod.snd (Stmt.Lemmas.eval_subst h body (i, st.1))
      have e2 := Stmt.Lemmas.writes_subst h body (i, st.1)
      exact Prod.ext e1.symm (by rw [List.map_append]; exact congrArg (_ ++ ·) e2.symm)) (ρ, [])).symm

/-- **The loads of a substituted statement satisfy `P'`** when the loads of the original satisfy `P`. The
substituted statement runs after the stores `ws0`; a load of the original after the stores `ws` is a load of the
substituted statement after `ws0` and the renamed `ws`, so there `P` has to imply `P'` on the renamed buffer and
the loads of the expression of every parameter have to satisfy `P'`. -/
theorem Stmt.Lemmas.loads_subst (h : σ.Agree c c' δ)
    {P : List (Write R S.outs) → {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P ws b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)),
      s.Loads P c ρ ws → (s.subst σ).Loads P' c' (Env.append ρ δ) (ws0 ++ ws.map σ.mapWrite) := by
  have he : ∀ (ws : List (Write R S.outs)) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ),
      e.Loads (P ws) c ρ → (e.subst σ).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' (Env.append ρ δ) :=
    fun ws _ ρ _ e => Expr.Lemmas.loads_subst h (hP ws) (hparam ws) ρ e
  induction s with
  | skip => intro ρ ws _; trivial
  | seq a b iha ihb =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.subst, Stmt.Loads, Stmt.Lemmas.eval_subst h, Stmt.Lemmas.writes_subst h, List.append_assoc,
      ← List.map_append]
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
    simp only [Stmt.subst, Stmt.Loads, Expr.Lemmas.eval_subst h]
    exact ⟨he ws ρ e hl.1, ih (e.eval c ρ, ρ) ws hl.2⟩
  | ite k t e iht ihe =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.subst, Stmt.Loads, Expr.Lemmas.eval_subst h]
    refine ⟨he ws ρ k hl.1, ?_⟩
    have hl2 := hl.2
    cases hk : k.eval c ρ with
    | true => rw [hk] at hl2; exact iht ρ ws hl2
    | false => rw [hk] at hl2; exact ihe ρ ws hl2
  | forRange lo hi body ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    obtain ⟨hlo, hhi, hbody⟩ := hl
    simp only [Stmt.subst, Stmt.Loads, Expr.Lemmas.eval_subst h]
    refine ⟨he ws ρ lo hlo, he ws ρ hi hhi, fun j hj => ?_⟩
    rw [Stmt.Lemmas.loop_states_subst h body (lo.eval c ρ) j ρ]
    simp only [List.append_assoc, ← List.map_append]
    exact ih _ _ (hbody j hj)
  | store b i e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.subst, Stmt.Loads]
    exact ⟨he ws ρ i hl.1, he ws ρ e hl.2⟩

/-- **The loads of the statement of a body that assigns its result satisfy `P'`** when the loads of the body
satisfy `P`. The statement runs after the stores `ws0`; whatever stores `ws` of the body come before a load, `P`
has to imply `P'` after `ws0` and the renamed `ws` on the renamed buffer, and the loads of the expression of
every parameter have to satisfy `P'` there. -/
theorem Body.Lemmas.loads_toAssign (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {τ : Ty} (dst : Var Δ τ) {Γ : List Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, b.Loads P c ρ → (b.toAssign σ dst).Loads P' c' (Env.append ρ δ) ws0 := by
  have he : ∀ (ws0 : List (Write R S'.outs)),
      (∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
        P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i) →
      (∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
        (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ) →
      ∀ {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ),
        e.Loads P c ρ → (e.subst σ).Loads (P' ws0) c' (Env.append ρ δ) := by
    intro ws0 hP hparam Γ ρ τ e
    refine Expr.Lemmas.loads_subst h (P' := P' ws0) (fun b i hb => ?_) (fun v => ?_) ρ e
    · simpa only [List.map_nil, List.append_nil] using hP [] b i hb
    · simpa only [List.map_nil, List.append_nil] using hparam [] v
  induction b generalizing ws0 with
  | ret e =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toAssign, Stmt.Loads]
    exact he ws0 hP hparam ρ e hl
  | letMut e rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toAssign, Stmt.Loads, Expr.Lemmas.eval_subst h]
    exact ⟨he ws0 hP hparam ρ e hl.1, ih ws0 hP hparam dst (e.eval c ρ, ρ) hl.2⟩
  | seq s rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toAssign, Stmt.Loads, Stmt.Lemmas.eval_subst h, Stmt.Lemmas.writes_subst h]
    refine ⟨?_, ?_⟩
    · have key := Stmt.Lemmas.loads_subst h (P := fun _ => P) (P' := P') ws0 hP hparam s ρ [] hl.1
      simpa only [List.map_nil, List.append_nil] using key
    · refine ih (ws0 ++ (s.writes c ρ).map σ.mapWrite) ?_ ?_ dst _ hl.2
      · intro ws σ₁ b i hb
        have key := hP (s.writes c ρ ++ ws) b i hb
        simpa only [List.map_append, List.append_assoc] using key
      · intro ws τ v
        have key := hparam (s.writes c ρ ++ ws) v
        simpa only [List.map_append, List.append_assoc] using key

/-- The loads of the statement of a body without locals of its own that assigns its result satisfy `P'` when the
loads of the body satisfy `P`. -/
theorem Body.Lemmas.loads_toAssign_nil (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    b.Loads P c () → (b.toAssign σ dst).Loads P' c' δ ws0 :=
  Body.Lemmas.loads_toAssign h ws0 hP hparam dst b ()

end NumLean.KernelLang
