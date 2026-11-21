module

public import NumLean.Kernel.IR.Loads
public import NumLean.Kernel.IR.EvalLemmas

/-!
# A computation depends on its buffers only through its loads: the proofs

`Ctx.AgreeOn`, and the proofs of `Expr.Lemmas.eval_congr_of_loads`, `Stmt.Lemmas.congr_of_loads` and of
`Expr.Lemmas.loads_of_mem`, `Stmt.Lemmas.loads_of_mem` (`IR/LoadsLemmas.lean`), by induction over the expression
and the statement; `Lemmas.forLoop_congr_states` for the loop.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- The two contexts differ at most in what their buffers hold at the indices that do not satisfy `P`. -/
structure Ctx.AgreeOn (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c c' : Ctx R S) : Prop where
  params : c'.params = c.params
  gid : c'.gid = c.gid
  odims : c'.odims = c.odims
  size : ∀ {σ : Ty} (b : Var S.bufs σ), (c'.bufs.get b).size = (c.bufs.get b).size
  dims : ∀ {σ : Ty} (b : Var S.bufs σ), (c'.bufs.get b).dims = (c.bufs.get b).dims
  read : ∀ {σ : Ty} (b : Var S.bufs σ) (i : Int), P b i → (c'.bufs.get b).read i = (c.bufs.get b).read i

/-- A loop computes the same with another step that agrees with its step on the states the loop goes through. -/
theorem Lemmas.forLoop_congr_states {α : Type} (lo : Int) (n : Nat) (step step' : Int → α → α) (a : α)
    (h : ∀ j : Nat, j < n → step' (lo + j) (forLoop lo j step a) = step (lo + j) (forLoop lo j step a)) :
    forLoop lo n step' a = forLoop lo n step a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Lemmas.forLoop_succ, Lemmas.forLoop_succ, ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    exact h n (Nat.lt_succ_self n)

/-- **An expression whose loads satisfy `P` evaluates to the same** in two contexts that agree on `P`. -/
theorem Internal.eval_congr_of_loads {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c c' : Ctx R S}
    (h : Ctx.AgreeOn P c c') {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → e.eval c' ρ = e.eval c ρ := by
  induction e with
  | var v => intro _; rfl
  | param v => intro _; simp only [Expr.eval, h.params]
  | gid => intro _; simp only [Expr.eval, h.gid]
  | len b => intro _; simp only [Expr.eval, h.size]
  | dim b k => intro _; simp only [Expr.eval, h.dims]
  | odim k => intro _; simp only [Expr.eval, h.odims]
  | gaxis r k => intro _; simp only [Expr.eval, h.odims, h.gid]
  | litInt n => intro _; rfl
  | litNat n => intro _; rfl
  | litSci m s e => intro _; rfl
  | litBool b => intro _; rfl
  | load b i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.eval, ih hl.1]
    exact h.read b _ hl.2
  | loadv b n i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.eval, ih hl.1]
    congr 1
    funext k
    exact h.read b _ (hl.2 k)
  | runa op a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, ih hl]
  | ineg a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, ih hl]
  | not a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, ih hl]
  | toReal a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, ih hl]
  | vconst a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, ih hl]
  | vuna op a ih => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, ih hl]
  | rbin op a b iha ihb => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, iha hl.1, ihb hl.2]
  | ibin op a b iha ihb => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, iha hl.1, ihb hl.2]
  | rcmp op a b iha ihb => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, iha hl.1, ihb hl.2]
  | icmp op a b iha ihb => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, iha hl.1, ihb hl.2]
  | and a b iha ihb => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, iha hl.1, ihb hl.2]
  | or a b iha ihb => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, iha hl.1, ihb hl.2]
  | vbin op a b iha ihb => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, iha hl.1, ihb hl.2]
  | dot a b iha ihb => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, iha hl.1, ihb hl.2]
  | comp a k iha ihk => intro hl; simp only [Expr.Loads] at hl; simp only [Expr.eval, iha hl.1, ihk hl.2]
  | select k a b ihk iha ihb =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.eval, ihk hl.1, iha hl.2.1, ihb hl.2.2]
  | vofFn f ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.eval]
    congr 1
    funext j
    exact ih j (hl j)
  | call fn xs ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.eval]
    congr 2
    funext j
    exact ih j (hl j)

/-- **A statement whose loads satisfy `P` leaves the same locals and issues the same stores** in two contexts
that agree on `P` (whatever stores were issued before a load). -/
theorem Internal.congr_of_loads {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop}
    {c c' : Ctx R S} (h : ∀ ws, Ctx.AgreeOn (P ws) c c') {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)), s.Loads P c ρ ws →
      s.eval c' ρ = s.eval c ρ ∧ s.writes c' ρ = s.writes c ρ := by
  induction s with
  | skip => intro ρ ws _; exact ⟨rfl, rfl⟩
  | seq a b iha ihb =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    obtain ⟨ea, wa⟩ := iha ρ ws hl.1
    obtain ⟨eb, wb⟩ := ihb _ _ hl.2
    simp only [Stmt.eval, Stmt.writes, ea, wa, eb, wb, and_self]
  | assign v e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.eval, Stmt.writes, Internal.eval_congr_of_loads (h ws) ρ e hl, and_self]
  | setComp v k e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.eval, Stmt.writes, Internal.eval_congr_of_loads (h ws) ρ k hl.1,
      Internal.eval_congr_of_loads (h ws) ρ e hl.2, and_self]
  | letMut e rest ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    obtain ⟨er, wr⟩ := ih _ _ hl.2
    simp only [Stmt.eval, Stmt.writes, Internal.eval_congr_of_loads (h ws) ρ e hl.1, er, wr, and_self]
  | ite k t e iht ihe =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.eval, Stmt.writes, Internal.eval_congr_of_loads (h ws) ρ k hl.1]
    cases hk : k.eval c ρ with
    | true =>
      have hl2 := hl.2
      rw [hk] at hl2
      exact iht ρ ws hl2
    | false =>
      have hl2 := hl.2
      rw [hk] at hl2
      exact ihe ρ ws hl2
  | forRange lo hi body ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    obtain ⟨hlo, hhi, hbody⟩ := hl
    simp only [Stmt.eval, Stmt.writes, Internal.eval_congr_of_loads (h ws) ρ lo hlo,
      Internal.eval_congr_of_loads (h ws) ρ hi hhi]
    -- the loop of the locals with the stores goes through the same states in both contexts
    have key := NumLean.KernelLang.Lemmas.forLoop_congr_states (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat)
      (fun i (st : Env R _ × List (Write R S.outs)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
      (fun i (st : Env R _ × List (Write R S.outs)) => ((body.eval c' (i, st.1)).2, st.2 ++ body.writes c' (i, st.1)))
      (ρ, []) (fun j hj => by
        obtain ⟨e1, e2⟩ := ih _ _ (hbody j hj)
        simp only [e1, e2])
    refine ⟨?_, congrArg Prod.snd key⟩
    have k1 := congrArg Prod.fst key
    have f1 := Stmt.Lemmas.writes_loop_fst (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat)
      (fun i ρ => (body.eval c' (i, ρ)).2) (fun i ρ => body.writes c' (i, ρ)) ρ []
    have f2 := Stmt.Lemmas.writes_loop_fst (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat)
      (fun i ρ => (body.eval c (i, ρ)).2) (fun i ρ => body.writes c (i, ρ)) ρ []
    rw [← f1, ← f2]
    exact k1
  | store b i e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.eval, Stmt.writes, Internal.eval_congr_of_loads (h ws) ρ i hl.1,
      Internal.eval_congr_of_loads (h ws) ρ e hl.2, and_self]

/-! ### The loads, from the buffers that occur in the syntax -/

/-- **A condition that holds at every index of the buffers that occur in an expression holds of its loads.** -/
theorem Expr.Internal.loads_of_mem {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S} {Γ : List Ty}
    (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    (∀ {σ : Ty} (b : Var S.bufs σ) (i : Int), b.idx ∈ e.loads → P b i) → e.Loads P c ρ := by
  induction e with
  | load b i ih =>
    intro h
    exact ⟨ih fun b' i' hm => h b' i' (List.mem_cons_of_mem _ hm), h b _ List.mem_cons_self⟩
  | loadv b n i ih =>
    intro h
    exact ⟨ih fun b' i' hm => h b' i' (List.mem_cons_of_mem _ hm), fun k => h b _ List.mem_cons_self⟩
  | select k a b ihk iha ihb =>
    intro h
    exact ⟨ihk fun b' i' hm => h b' i' (List.mem_append_left _ (List.mem_append_left _ hm)),
      iha fun b' i' hm => h b' i' (List.mem_append_left _ (List.mem_append_right _ hm)),
      ihb fun b' i' hm => h b' i' (List.mem_append_right _ hm)⟩
  | vofFn f ih =>
    intro h j
    exact ih j fun b' i' hm => h b' i' (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hm⟩)
  | call fn xs ih =>
    intro h j
    exact ih j fun b' i' hm => h b' i' (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hm⟩)
  | var _ | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _
  | litBool _ => intro _; trivial
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih => intro h; exact ih h
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb | and a b iha ihb
  | or a b iha ihb | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb =>
    intro h
    exact ⟨iha fun b' i' hm => h b' i' (List.mem_append_left _ hm),
      ihb fun b' i' hm => h b' i' (List.mem_append_right _ hm)⟩

/-- **A condition that holds at every index of the buffers that occur in a statement holds of its loads**,
whatever stores were issued before. -/
theorem Stmt.Internal.loads_of_mem {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S}
    {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)),
      (∀ (ws : List (Write R S.outs)) {σ : Ty} (b : Var S.bufs σ) (i : Int), b.idx ∈ s.loads → P ws b i) →
      s.Loads P c ρ ws := by
  induction s with
  | skip => intro _ _ _; trivial
  | seq a b iha ihb =>
    intro ρ ws h
    exact ⟨iha ρ ws fun ws' _ b' i' hm => h ws' b' i' (List.mem_append_left _ hm),
      ihb _ _ fun ws' _ b' i' hm => h ws' b' i' (List.mem_append_right _ hm)⟩
  | assign v e => intro ρ ws h; exact Expr.Internal.loads_of_mem ρ e fun b' i' hm => h ws b' i' hm
  | setComp v k e =>
    intro ρ ws h
    exact ⟨Expr.Internal.loads_of_mem ρ k fun b' i' hm => h ws b' i' (List.mem_append_left _ hm),
      Expr.Internal.loads_of_mem ρ e fun b' i' hm => h ws b' i' (List.mem_append_right _ hm)⟩
  | letMut e rest ih =>
    intro ρ ws h
    exact ⟨Expr.Internal.loads_of_mem ρ e fun b' i' hm => h ws b' i' (List.mem_append_left _ hm),
      ih _ _ fun ws' _ b' i' hm => h ws' b' i' (List.mem_append_right _ hm)⟩
  | ite k t e iht ihe =>
    intro ρ ws h
    refine ⟨Expr.Internal.loads_of_mem ρ k fun b' i' hm =>
      h ws b' i' (List.mem_append_left _ (List.mem_append_left _ hm)), ?_⟩
    cases k.eval c ρ with
    | true => exact iht ρ ws fun ws' _ b' i' hm => h ws' b' i' (List.mem_append_left _ (List.mem_append_right _ hm))
    | false => exact ihe ρ ws fun ws' _ b' i' hm => h ws' b' i' (List.mem_append_right _ hm)
  | forRange lo hi body ih =>
    intro ρ ws h
    exact ⟨Expr.Internal.loads_of_mem ρ lo fun b' i' hm =>
        h ws b' i' (List.mem_append_left _ (List.mem_append_left _ hm)),
      Expr.Internal.loads_of_mem ρ hi fun b' i' hm =>
        h ws b' i' (List.mem_append_left _ (List.mem_append_right _ hm)),
      fun j _ => ih _ _ fun ws' _ b' i' hm => h ws' b' i' (List.mem_append_right _ hm)⟩
  | store b i e =>
    intro ρ ws h
    exact ⟨Expr.Internal.loads_of_mem ρ i fun b' i' hm => h ws b' i' (List.mem_append_left _ hm),
      Expr.Internal.loads_of_mem ρ e fun b' i' hm => h ws b' i' (List.mem_append_right _ hm)⟩

end NumLean.KernelLang
