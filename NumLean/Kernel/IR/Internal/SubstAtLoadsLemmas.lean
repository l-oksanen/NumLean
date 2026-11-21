module

public import NumLean.Kernel.IR.Internal.SubstAtLemmas
public import NumLean.Kernel.IR.Internal.SubstLoadsLemmas

/-!
# The loads of a tree substituted at another position

The lemmas of `IR/Internal/SubstLoadsLemmas.lean` for a substitution that also replaces the position in the
launch (`SubstAt`). The loads of the substituted tree are the loads of the tree, through the renaming of the
buffers, the loads of the expressions that the parameters were replaced by, and the loads of the expressions of
the position (`SubstAt.PosLoads`: of `σ.gid`, `σ.gaxis r k`, `σ.odim k`).

* `Expr.Lemmas.loads_substAt`, `Stmt.Lemmas.loads_substAt`, `Stmt.Lemmas.loop_states_substAt`;
* `Body.Lemmas.loads_toAssignAt`, `Body.Lemmas.loads_toAssignAt_nil`;
* `SubstAt.Lemmas.posLoads_atItem`: the expressions of the position of `Subst.atItem σ g` load what `g` loads;
  `SubstAt.Lemmas.posLoads_toAt`: the substitution that keeps the position loads nothing for it.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {Δ : List Ty} {c : Ctx R S} {c' : Ctx R S'} {δ : Env R Δ}

/-- The stride of an axis of the launch performs no load. -/
theorem Expr.Lemmas.loads_axisStrideE {Γ : List Ty} (P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop) (c : Ctx R S)
    (ρ : Env R Γ) (r k : Nat) : (Expr.axisStrideE (S := S) (Γ := Γ) r k).Loads P c ρ := by
  have key : ∀ (l : List Nat) (acc : Expr S Γ .int), acc.Loads P c ρ →
      (l.foldl (fun acc l => Expr.ibin .mul acc (.odim l)) acc).Loads P c ρ := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a l ih => intro acc h; exact ih _ ⟨h, trivial⟩
  exact key _ _ trivial

/-- **`Expr.gaxisAt` loads what the position `g` loads.** -/
theorem Expr.Lemmas.loads_gaxisAt {Γ : List Ty} (P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop) (c : Ctx R S)
    (ρ : Env R Γ) (g : Expr S Γ .int) (hg : g.Loads P c ρ) (r k : Nat) : (Expr.gaxisAt g r k).Loads P c ρ := by
  unfold Expr.gaxisAt
  split
  · exact ⟨hg, Expr.Lemmas.loads_axisStrideE P c ρ r k⟩
  · exact ⟨⟨hg, Expr.Lemmas.loads_axisStrideE P c ρ r k⟩, trivial⟩

/-- **The expressions of the position of a tree placed at the item `g` load what `g` loads.** -/
theorem SubstAt.Lemmas.posLoads_atItem (σ : Subst S S' Δ) (g : Expr S' Δ .int)
    (P : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop) (c' : Ctx R S') (δ : Env R Δ) (hg : g.Loads P c' δ) :
    (σ.atItem g).PosLoads P c' δ :=
  ⟨hg, fun r k => Expr.Lemmas.loads_gaxisAt P c' δ g hg r k, fun _ => trivial⟩

/-- The substitution that keeps the position performs no load for it. -/
theorem SubstAt.Lemmas.posLoads_toAt (σ : Subst S S' Δ) (P : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop)
    (c' : Ctx R S') (δ : Env R Δ) : σ.toAt.PosLoads P c' δ :=
  ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩

variable {σ : SubstAt S S' Δ}

/-- **The loads of a substituted expression satisfy `P'`** when the loads of the original satisfy `P`, a load
that satisfies `P` satisfies `P'` on the renamed buffer, and the loads of the expression of every parameter
and of the position (`SubstAt.PosLoads`) satisfy `P'`. -/
theorem Expr.Lemmas.loads_substAt (h : σ.Agree c c' δ)
    {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {P' : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop}
    (hP : ∀ {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int), P b i → P' (σ.buf b) i)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).Loads P' c' δ) (hpos : σ.PosLoads P' c' δ)
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.substAt σ).Loads P' c' (Env.append ρ δ) := by
  induction e with
  | var v => intro _; trivial
  | param v =>
    intro _
    simp only [Expr.substAt]
    exact (Expr.Lemmas.loads_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _).2 (hparam v)
  | gid =>
    intro _
    simp only [Expr.substAt]
    exact (Expr.Lemmas.loads_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _).2 hpos.1
  | len b => intro _; trivial
  | dim b k => intro _; trivial
  | odim k =>
    intro _
    simp only [Expr.substAt]
    exact (Expr.Lemmas.loads_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _).2 (hpos.2.2 k)
  | gaxis r k =>
    intro _
    simp only [Expr.substAt]
    exact (Expr.Lemmas.loads_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _).2 (hpos.2.1 r k)
  | litInt n => intro _; trivial
  | litNat n => intro _; trivial
  | litSci m s e => intro _; trivial
  | litBool b => intro _; trivial
  | load b i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.substAt, Expr.Loads, Expr.Lemmas.eval_substAt h]
    exact ⟨ih hl.1, hP b _ hl.2⟩
  | loadv b n i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.substAt, Expr.Loads, Expr.Lemmas.eval_substAt h]
    exact ⟨ih hl.1, fun k => hP b _ (hl.2 k)⟩
  | runa op a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ih hl
  | ineg a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ih hl
  | not a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ih hl
  | toReal a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ih hl
  | vconst a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ih hl
  | vuna op a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ih hl
  | rbin op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | ibin op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | rcmp op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | icmp op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | and a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | or a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | vbin op a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | dot a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | comp a k iha ihk =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.substAt, Expr.Loads]; exact ⟨iha hl.1, ihk hl.2⟩
  | select k a b ihk iha ihb =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.substAt, Expr.Loads]
    exact ⟨ihk hl.1, iha hl.2.1, ihb hl.2.2⟩
  | vofFn f ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.substAt, Expr.Loads]
    exact fun j => ih j (hl j)
  | call fn xs ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.substAt, Expr.Loads]
    exact fun j => ih j (hl j)

/-- The locals and the stores after `n` iterations of a substituted loop body are the locals of the original loop
with the outer locals appended, and the stores of the original loop renamed. -/
theorem Stmt.Lemmas.loop_states_substAt (h : σ.Agree c c' δ) {Γ : List Ty} (body : Stmt S (.int :: Γ)) (lo : Int)
    (n : Nat) (ρ : Env R Γ) :
    forLoop lo n
        (fun i (st : Env R (Γ ++ Δ) × List (Write R S'.outs)) =>
          (((body.substAt σ).eval c' (i, st.1)).2, st.2 ++ (body.substAt σ).writes c' (i, st.1)))
        (Env.append ρ δ, [])
      = ((fun st : Env R Γ × List (Write R S.outs) => (Env.append st.1 δ, st.2.map σ.toSubst.mapWrite))
          (forLoop lo n
            (fun i (st : Env R Γ × List (Write R S.outs)) =>
              ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
            (ρ, []))) :=
  (NumLean.KernelLang.Lemmas.forLoop_map
    (fun st : Env R Γ × List (Write R S.outs) => (Env.append st.1 δ, st.2.map σ.toSubst.mapWrite)) lo n
    (fun i (st : Env R Γ × List (Write R S.outs)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
    (fun i (st : Env R (Γ ++ Δ) × List (Write R S'.outs)) =>
      (((body.substAt σ).eval c' (i, st.1)).2, st.2 ++ (body.substAt σ).writes c' (i, st.1)))
    (fun i st => by
      have e1 := congrArg Prod.snd (Stmt.Lemmas.eval_substAt h body (i, st.1))
      have e2 := Stmt.Lemmas.writes_substAt h body (i, st.1)
      exact Prod.ext e1.symm (by rw [List.map_append]; exact congrArg (_ ++ ·) e2.symm)) (ρ, [])).symm

/-- **The loads of a substituted statement satisfy `P'`** when the loads of the original satisfy `P`. The
substituted statement runs after the stores `ws0`; a load of the original after the stores `ws` is a load of the
substituted statement after `ws0` and the renamed `ws`, so there `P` has to imply `P'` on the renamed buffer and
the loads of the expression of every parameter have to satisfy `P'`. -/
theorem Stmt.Lemmas.loads_substAt (h : σ.Agree c c' δ)
    {P : List (Write R S.outs) → {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P ws b i → P' (ws0 ++ ws.map σ.toSubst.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.toSubst.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.toSubst.mapWrite)) c' δ)
    {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)),
      s.Loads P c ρ ws → (s.substAt σ).Loads P' c' (Env.append ρ δ) (ws0 ++ ws.map σ.toSubst.mapWrite) := by
  have he : ∀ (ws : List (Write R S.outs)) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ),
      e.Loads (P ws) c ρ → (e.substAt σ).Loads (P' (ws0 ++ ws.map σ.toSubst.mapWrite)) c' (Env.append ρ δ) :=
    fun ws _ ρ _ e => Expr.Lemmas.loads_substAt h (hP ws) (hparam ws) (hpos ws) ρ e
  induction s with
  | skip => intro ρ ws _; trivial
  | seq a b iha ihb =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.substAt, Stmt.Loads, Stmt.Lemmas.eval_substAt h, Stmt.Lemmas.writes_substAt h, List.append_assoc,
      ← List.map_append]
    exact ⟨iha ρ ws hl.1, ihb _ _ hl.2⟩
  | assign v e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.substAt, Stmt.Loads]
    exact he ws ρ e hl
  | setComp v k e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.substAt, Stmt.Loads]
    exact ⟨he ws ρ k hl.1, he ws ρ e hl.2⟩
  | letMut e rest ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.substAt, Stmt.Loads, Expr.Lemmas.eval_substAt h]
    exact ⟨he ws ρ e hl.1, ih (e.eval c ρ, ρ) ws hl.2⟩
  | ite k t e iht ihe =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.substAt, Stmt.Loads, Expr.Lemmas.eval_substAt h]
    refine ⟨he ws ρ k hl.1, ?_⟩
    have hl2 := hl.2
    cases hk : k.eval c ρ with
    | true => rw [hk] at hl2; exact iht ρ ws hl2
    | false => rw [hk] at hl2; exact ihe ρ ws hl2
  | forRange lo hi body ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    obtain ⟨hlo, hhi, hbody⟩ := hl
    simp only [Stmt.substAt, Stmt.Loads, Expr.Lemmas.eval_substAt h]
    refine ⟨he ws ρ lo hlo, he ws ρ hi hhi, fun j hj => ?_⟩
    rw [Stmt.Lemmas.loop_states_substAt h body (lo.eval c ρ) j ρ]
    simp only [List.append_assoc, ← List.map_append]
    exact ih _ _ (hbody j hj)
  | store b i e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.substAt, Stmt.Loads]
    exact ⟨he ws ρ i hl.1, he ws ρ e hl.2⟩

/-- **The loads of the statement of a body that assigns its result satisfy `P'`** when the loads of the body
satisfy `P`. The statement runs after the stores `ws0`; whatever stores `ws` of the body come before a load, `P`
has to imply `P'` after `ws0` and the renamed `ws` on the renamed buffer, and the loads of the expression of
every parameter have to satisfy `P'` there. -/
theorem Body.Lemmas.loads_toAssignAt (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.toSubst.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.toSubst.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.toSubst.mapWrite)) c' δ)
    {τ : Ty} (dst : Var Δ τ) {Γ : List Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, b.Loads P c ρ → (b.toAssignAt σ dst).Loads P' c' (Env.append ρ δ) ws0 := by
  have he : ∀ (ws0 : List (Write R S'.outs)),
      (∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
        P b i → P' (ws0 ++ ws.map σ.toSubst.mapWrite) (σ.buf b) i) →
      (∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
        (σ.param v).Loads (P' (ws0 ++ ws.map σ.toSubst.mapWrite)) c' δ) →
      (∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.toSubst.mapWrite)) c' δ) →
      ∀ {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ),
        e.Loads P c ρ → (e.substAt σ).Loads (P' ws0) c' (Env.append ρ δ) := by
    intro ws0 hP hparam hpos Γ ρ τ e
    refine Expr.Lemmas.loads_substAt h (P' := P' ws0) (fun b i hb => ?_) (fun v => ?_) ?_ ρ e
    · simpa only [List.map_nil, List.append_nil] using hP [] b i hb
    · simpa only [List.map_nil, List.append_nil] using hparam [] v
    · simpa only [List.map_nil, List.append_nil] using hpos []
  induction b generalizing ws0 with
  | ret e =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toAssignAt, Stmt.Loads]
    exact he ws0 hP hparam hpos ρ e hl
  | letMut e rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toAssignAt, Stmt.Loads, Expr.Lemmas.eval_substAt h]
    exact ⟨he ws0 hP hparam hpos ρ e hl.1, ih ws0 hP hparam hpos dst (e.eval c ρ, ρ) hl.2⟩
  | seq s rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toAssignAt, Stmt.Loads, Stmt.Lemmas.eval_substAt h, Stmt.Lemmas.writes_substAt h]
    refine ⟨?_, ?_⟩
    · have key := Stmt.Lemmas.loads_substAt h (P := fun _ => P) (P' := P') ws0 hP hparam hpos s ρ [] hl.1
      simpa only [List.map_nil, List.append_nil] using key
    · refine ih (ws0 ++ (s.writes c ρ).map σ.toSubst.mapWrite) ?_ ?_ ?_ dst _ hl.2
      · intro ws σ₁ b i hb
        have key := hP (s.writes c ρ ++ ws) b i hb
        simpa only [List.map_append, List.append_assoc] using key
      · intro ws τ v
        have key := hparam (s.writes c ρ ++ ws) v
        simpa only [List.map_append, List.append_assoc] using key
      · intro ws
        have key := hpos (s.writes c ρ ++ ws)
        simpa only [List.map_append, List.append_assoc] using key

/-- The loads of the statement of a body without locals of its own that assigns its result satisfy `P'` when the
loads of the body satisfy `P`. -/
theorem Body.Lemmas.loads_toAssignAt_nil (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.toSubst.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.toSubst.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.toSubst.mapWrite)) c' δ)
    {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    b.Loads P c () → (b.toAssignAt σ dst).Loads P' c' δ ws0 :=
  Body.Lemmas.loads_toAssignAt h ws0 hP hparam hpos dst b ()

end NumLean.KernelLang
