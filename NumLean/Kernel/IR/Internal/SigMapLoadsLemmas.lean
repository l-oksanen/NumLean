module

public import NumLean.Kernel.IR.Internal.SigMapLemmas
public import NumLean.Kernel.IR.LoadsLemmas

/-!
# The loads of a renamed tree

The loads of a tree with its parameters and buffers renamed (`SigMap`, `IR/Internal/SigMap.lean`) are the loads
of the tree, from the renamed buffers. For contexts that agree along a renaming `f` (`SigMap.Agree f c c'`):

* `Expr.Lemmas.loads_mapSig`: when the condition `P` of a load implies the condition `P'` of the renamed
  buffer, the loads of `e.mapSig f` satisfy `P'` when those of `e` satisfy `P`;
* `Stmt.Lemmas.loop_states_mapSig`, `Stmt.Lemmas.loads_mapSig`: the same for a statement, where the conditions
  depend on the stores issued before the load: the renamed statement runs after the stores `ws0`;
* `Body.Lemmas.loads_toStmt`: the same for the statement of a body that stores its result (the kernel of a
  per-element kernel: `ElemKernel.toKernel`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {f : SigMap S S'} {c : Ctx R S} {c' : Ctx R S'}

/-- **The loads of a renamed expression satisfy `P'`** when the loads of the original satisfy `P` and a load
that satisfies `P` satisfies `P'` on the renamed buffer. -/
theorem Expr.Lemmas.loads_mapSig (h : f.Agree c c')
    {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {P' : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop}
    (hP : ∀ {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int), P b i → P' (f.buf b) i)
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.mapSig f).Loads P' c' ρ := by
  induction e with
  | var _ | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _ | litBool _ =>
    intro _; trivial
  | load b i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.mapSig, Expr.Loads, Expr.Lemmas.eval_mapSig h]
    exact ⟨ih hl.1, hP b _ hl.2⟩
  | loadv b n i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.mapSig, Expr.Loads, Expr.Lemmas.eval_mapSig h]
    exact ⟨ih hl.1, fun k => hP b _ (hl.2 k)⟩
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.mapSig, Expr.Loads]; exact ih hl
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb | and a b iha ihb
  | or a b iha ihb | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.mapSig, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | select k a b ihk iha ihb =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.mapSig, Expr.Loads]
    exact ⟨ihk hl.1, iha hl.2.1, ihb hl.2.2⟩
  | vofFn g ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.mapSig, Expr.Loads]
    exact fun j => ih j (hl j)
  | call fn xs ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.mapSig, Expr.Loads]
    exact fun j => ih j (hl j)

/-- The locals and the stores after `n` iterations of a renamed loop body are the locals of the original loop,
and the stores of the original loop renamed. -/
theorem Stmt.Lemmas.loop_states_mapSig (h : f.Agree c c') {Γ : List Ty} (body : Stmt S (.int :: Γ)) (lo : Int)
    (n : Nat) (ρ : Env R Γ) :
    forLoop lo n
        (fun i (st : Env R Γ × List (Write R S'.outs)) =>
          (((body.mapSig f).eval c' (i, st.1)).2, st.2 ++ (body.mapSig f).writes c' (i, st.1)))
        (ρ, [])
      = ((fun st : Env R Γ × List (Write R S.outs) => (st.1, st.2.map (Write.mapOut f)))
          (forLoop lo n
            (fun i (st : Env R Γ × List (Write R S.outs)) =>
              ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
            (ρ, []))) :=
  (NumLean.KernelLang.Lemmas.forLoop_map
    (fun st : Env R Γ × List (Write R S.outs) => (st.1, st.2.map (Write.mapOut f))) lo n
    (fun i (st : Env R Γ × List (Write R S.outs)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
    (fun i (st : Env R Γ × List (Write R S'.outs)) =>
      (((body.mapSig f).eval c' (i, st.1)).2, st.2 ++ (body.mapSig f).writes c' (i, st.1)))
    (fun i st => by
      simp only [Stmt.Lemmas.eval_mapSig h, Stmt.Lemmas.writes_mapSig h, List.map_append]) (ρ, [])).symm

/-- **The loads of a renamed statement satisfy `P'`** when the loads of the original satisfy `P`. The renamed
statement runs after the stores `ws0`; a load of the original after the stores `ws` is a load of the renamed
statement after `ws0` and the renamed `ws`, so there `P` has to imply `P'` on the renamed buffer. -/
theorem Stmt.Lemmas.loads_mapSig (h : f.Agree c c')
    {P : List (Write R S.outs) → {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P ws b i → P' (ws0 ++ ws.map (Write.mapOut f)) (f.buf b) i)
    {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)),
      s.Loads P c ρ ws → (s.mapSig f).Loads P' c' ρ (ws0 ++ ws.map (Write.mapOut f)) := by
  have he : ∀ (ws : List (Write R S.outs)) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ),
      e.Loads (P ws) c ρ → (e.mapSig f).Loads (P' (ws0 ++ ws.map (Write.mapOut f))) c' ρ :=
    fun ws _ ρ _ e => Expr.Lemmas.loads_mapSig h (hP ws) ρ e
  induction s with
  | skip => intro ρ ws _; trivial
  | seq a b iha ihb =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.mapSig, Stmt.Loads, Stmt.Lemmas.eval_mapSig h, Stmt.Lemmas.writes_mapSig h, List.append_assoc,
      ← List.map_append]
    exact ⟨iha ρ ws hl.1, ihb _ _ hl.2⟩
  | assign v e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.mapSig, Stmt.Loads]
    exact he ws ρ e hl
  | setComp v k e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.mapSig, Stmt.Loads]
    exact ⟨he ws ρ k hl.1, he ws ρ e hl.2⟩
  | letMut e rest ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.mapSig, Stmt.Loads, Expr.Lemmas.eval_mapSig h]
    exact ⟨he ws ρ e hl.1, ih (e.eval c ρ, ρ) ws hl.2⟩
  | ite k t e iht ihe =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.mapSig, Stmt.Loads, Expr.Lemmas.eval_mapSig h]
    refine ⟨he ws ρ k hl.1, ?_⟩
    have hl2 := hl.2
    cases hk : k.eval c ρ with
    | true => rw [hk] at hl2; exact iht ρ ws hl2
    | false => rw [hk] at hl2; exact ihe ρ ws hl2
  | forRange lo hi body ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    obtain ⟨hlo, hhi, hbody⟩ := hl
    simp only [Stmt.mapSig, Stmt.Loads, Expr.Lemmas.eval_mapSig h]
    refine ⟨he ws ρ lo hlo, he ws ρ hi hhi, fun j hj => ?_⟩
    rw [Stmt.Lemmas.loop_states_mapSig h body (lo.eval c ρ) j ρ]
    simp only [List.append_assoc, ← List.map_append]
    exact ih _ _ (hbody j hj)
  | store b i e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.mapSig, Stmt.Loads]
    exact ⟨he ws ρ i hl.1, he ws ρ e hl.2⟩

/-- **The loads of the statement of a body that stores its result satisfy `P'`** when the loads of the body
satisfy `P`. The statement runs after the stores `ws0`; whatever stores `ws` of the body come before a load, `P`
has to imply `P'` after `ws0` and the renamed `ws` on the renamed buffer. -/
theorem Body.Lemmas.loads_toStmt (h : f.Agree c c') {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map (Write.mapOut f)) (f.buf b) i)
    {τ : Ty} (o : Var S'.outs τ) {Γ : List Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, b.Loads P c ρ → (b.toStmt f o).Loads P' c' ρ ws0 := by
  have he : ∀ (ws0 : List (Write R S'.outs)),
      (∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
        P b i → P' (ws0 ++ ws.map (Write.mapOut f)) (f.buf b) i) →
      ∀ {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ),
        e.Loads P c ρ → (e.mapSig f).Loads (P' ws0) c' ρ := by
    intro ws0 hP Γ ρ τ e
    refine Expr.Lemmas.loads_mapSig h (P' := P' ws0) (fun b i hb => ?_) ρ e
    simpa only [List.map_nil, List.append_nil] using hP [] b i hb
  induction b generalizing ws0 with
  | ret e =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toStmt, Stmt.Loads, Expr.Loads, true_and]
    exact he ws0 hP ρ e hl
  | letMut e rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toStmt, Stmt.Loads, Expr.Lemmas.eval_mapSig h]
    exact ⟨he ws0 hP ρ e hl.1, ih ws0 hP o (e.eval c ρ, ρ) hl.2⟩
  | seq s rest ih =>
    intro ρ hl
    simp only [Body.Loads] at hl
    simp only [Body.toStmt, Stmt.Loads, Stmt.Lemmas.eval_mapSig h, Stmt.Lemmas.writes_mapSig h]
    refine ⟨?_, ?_⟩
    · have key := Stmt.Lemmas.loads_mapSig h (P := fun _ => P) (P' := P') ws0 hP s ρ [] hl.1
      simpa only [List.map_nil, List.append_nil] using key
    · refine ih (ws0 ++ (s.writes c ρ).map (Write.mapOut f)) ?_ o _ hl.2
      intro ws σ₁ b i hb
      have key := hP (s.writes c ρ ++ ws) b i hb
      simpa only [List.map_append, List.append_assoc] using key

end NumLean.KernelLang
