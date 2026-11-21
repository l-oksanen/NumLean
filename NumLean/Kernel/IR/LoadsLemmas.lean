module

public import NumLean.Kernel.IR.Loads
public import NumLean.Kernel.IR.EvalLemmas

/-!
# A computation depends on its buffers only through its loads

`Ctx.AgreeOn P c c'`: the contexts `c` and `c'` have the same parameters, position and buffer sizes, and their
buffers hold the same element at every index that satisfies `P`.

* `Expr.Lemmas.eval_congr_of_loads`: when every load of `e` satisfies `P`, `e` evaluates to the same in both;
* `Stmt.Lemmas.eval_congr_of_loads`, `Stmt.Lemmas.writes_congr_of_loads`: a statement whose loads satisfy `P`
  leaves the same locals and issues the same stores in both.

So a work item that loads from a buffer only where the buffer has not changed computes what it computes from the
unchanged buffer: the fact under an update in place (`Run/InPlace.lean`).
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
theorem Expr.Lemmas.eval_congr_of_loads {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c c' : Ctx R S}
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
theorem Stmt.Lemmas.congr_of_loads {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop}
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
    simp only [Stmt.eval, Stmt.writes, Expr.Lemmas.eval_congr_of_loads (h ws) ρ e hl, and_self]
  | setComp v k e =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.eval, Stmt.writes, Expr.Lemmas.eval_congr_of_loads (h ws) ρ k hl.1,
      Expr.Lemmas.eval_congr_of_loads (h ws) ρ e hl.2, and_self]
  | letMut e rest ih =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    obtain ⟨er, wr⟩ := ih _ _ hl.2
    simp only [Stmt.eval, Stmt.writes, Expr.Lemmas.eval_congr_of_loads (h ws) ρ e hl.1, er, wr, and_self]
  | ite k t e iht ihe =>
    intro ρ ws hl
    simp only [Stmt.Loads] at hl
    simp only [Stmt.eval, Stmt.writes, Expr.Lemmas.eval_congr_of_loads (h ws) ρ k hl.1]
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
    simp only [Stmt.eval, Stmt.writes, Expr.Lemmas.eval_congr_of_loads (h ws) ρ lo hlo,
      Expr.Lemmas.eval_congr_of_loads (h ws) ρ hi hhi]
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
    simp only [Stmt.eval, Stmt.writes, Expr.Lemmas.eval_congr_of_loads (h ws) ρ i hl.1,
      Expr.Lemmas.eval_congr_of_loads (h ws) ρ e hl.2, and_self]

/-- A statement whose loads satisfy `P` leaves the same locals in two contexts that agree on `P`. -/
theorem Stmt.Lemmas.eval_congr_of_loads {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop}
    {c c' : Ctx R S} (h : ∀ ws, Ctx.AgreeOn (P ws) c c') {Γ : List Ty} (s : Stmt S Γ) (ρ : Env R Γ)
    (ws : List (Write R S.outs)) (hl : s.Loads P c ρ ws) : s.eval c' ρ = s.eval c ρ :=
  (Stmt.Lemmas.congr_of_loads h s ρ ws hl).1

/-- A statement whose loads satisfy `P` issues the same stores in two contexts that agree on `P`. -/
theorem Stmt.Lemmas.writes_congr_of_loads {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop}
    {c c' : Ctx R S} (h : ∀ ws, Ctx.AgreeOn (P ws) c c') {Γ : List Ty} (s : Stmt S Γ) (ρ : Env R Γ)
    (ws : List (Write R S.outs)) (hl : s.Loads P c ρ ws) : s.writes c' ρ = s.writes c ρ :=
  (Stmt.Lemmas.congr_of_loads h s ρ ws hl).2

end NumLean.KernelLang
