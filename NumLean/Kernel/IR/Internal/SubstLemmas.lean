module

public import NumLean.Kernel.IR.Internal.Subst
public import NumLean.Kernel.IR.Internal.SigMapLemmas

/-!
# Substituting the parameters does not change the meaning

For contexts and outer locals that agree along a substitution `σ` (`Subst.Agree σ c c' δ`), and the locals
`Env.append ρ δ` (the locals `ρ` of the tree, then the outer locals `δ`):

* `Env.Lemmas.get_append_inl`, `get_append_inr`, `set_append_inl`, `set_append_inr`: reading and assigning a
  variable of one of two environments, one after the other;
* `Expr.Lemmas.eval_rename`: an expression with renamed locals computes what the original computes on the locals
  the renaming reads;
* `Expr.Lemmas.eval_subst`, `Stmt.Lemmas.eval_subst`: a substituted expression computes what the original
  computes, and a substituted statement leaves the locals the original leaves, with **the outer locals
  untouched**;
* `Stmt.Lemmas.writes_subst`: a substituted statement issues the stores of the original, to the renamed buffers;
* `Body.Lemmas.eval_toAssign`, `Body.Lemmas.writes_toAssign`: the statement of a body that assigns its result
  leaves the locals of the body (`Body.locals`) and **the outer locals with the value of the body in `dst`**, and
  it issues the stores of the body. `eval_toAssign_nil`, `writes_toAssign_nil` are the case of a body without
  locals of its own.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Env

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A variable of the first of two environments, read in both, is read in the first. -/
theorem Env.Lemmas.get_append_inl : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ) (ρ : Env R Γ) (δ : Env R Δ),
    (Env.append ρ δ).get (Var.inl v) = ρ.get v
  | _ :: _, _, _, .here, _, _ => rfl
  | _ :: _, _, _, .there v, ρ, δ => Env.Lemmas.get_append_inl v ρ.2 δ

/-- A variable of the second of two environments, read in both, is read in the second. -/
theorem Env.Lemmas.get_append_inr : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (ρ : Env R Γ)
    (δ : Env R Δ), (Env.append ρ δ).get (Var.inr Γ v) = δ.get v
  | [], _, _, _, _, _ => rfl
  | _ :: Γ, _, _, v, ρ, δ => Env.Lemmas.get_append_inr Γ v ρ.2 δ

/-- Assigning a variable of the first of two environments changes the first only. -/
theorem Env.Lemmas.set_append_inl : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ) (x : τ.denote R) (ρ : Env R Γ)
    (δ : Env R Δ), (Env.append ρ δ).set (Var.inl v) x = Env.append (ρ.set v x) δ
  | _ :: _, _, _, .here, _, _, _ => rfl
  | _ :: _, _, _, .there v, x, ρ, δ => by
    simp only [Var.inl, Env.append, Env.set, Env.Lemmas.set_append_inl v x ρ.2 δ]

/-- Assigning a variable of the second of two environments changes the second only. -/
theorem Env.Lemmas.set_append_inr : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (x : τ.denote R)
    (ρ : Env R Γ) (δ : Env R Δ), (Env.append ρ δ).set (Var.inr Γ v) x = Env.append ρ (δ.set v x)
  | [], _, _, _, _, _, _ => rfl
  | _ :: Γ, _, _, v, x, ρ, δ => by
    simp only [Var.inr, Env.append, Env.set, Env.Lemmas.set_append_inr Γ v x ρ.2 δ]

end Env

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {Δ : List Ty} {σ : Subst S S' Δ} {c : Ctx R S} {c' : Ctx R S'} {δ : Env R Δ}

/-- An expression with renamed locals computes what the original computes, on locals in which every renamed
variable has the value of the original one. -/
theorem Expr.Lemmas.eval_rename {Γ Γ' : List Ty} {r : {τ : Ty} → Var Γ τ → Var Γ' τ} {ρ : Env R Γ}
    {ρ' : Env R Γ'} (h : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (r v) = ρ.get v) {τ : Ty} (e : Expr S Γ τ) :
    (e.rename r).eval c ρ' = e.eval c ρ := by
  induction e <;> simp only [Expr.rename, Expr.eval, *]

/-- A substituted expression computes what the original computes. -/
theorem Expr.Lemmas.eval_subst (h : σ.Agree c c' δ) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    (e.subst σ).eval c' (Env.append ρ δ) = e.eval c ρ := by
  induction e with
  | param v =>
    simp only [Expr.subst, Expr.eval]
    rw [Expr.Lemmas.eval_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ), h.param]
  | _ => simp only [Expr.subst, Expr.eval, Env.Lemmas.get_append_inl, h.buf, h.gid, h.odims, *]

/-- A substituted statement leaves the locals the original leaves, and the outer locals as they were. -/
theorem Stmt.Lemmas.eval_subst (h : σ.Agree c c' δ) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ ρ : Env R Γ, (s.subst σ).eval c' (Env.append ρ δ) = Env.append (s.eval c ρ) δ := by
  induction s with
  | skip => intro ρ; rfl
  | seq a b iha ihb => intro ρ; simp only [Stmt.subst, Stmt.eval, iha, ihb]
  | assign v e =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Lemmas.eval_subst h, Env.Lemmas.set_append_inl]
  | setComp v k e =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Lemmas.eval_subst h, Env.Lemmas.get_append_inl,
      Env.Lemmas.set_append_inl]
  | letMut e rest ih =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Lemmas.eval_subst h]
    exact congrArg Prod.snd (ih (e.eval c ρ, ρ))
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Lemmas.eval_subst h, iht, ihe]
    cases k.eval c ρ <;> rfl
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.subst, Stmt.eval, Expr.Lemmas.eval_subst h]
    exact (NumLean.KernelLang.Lemmas.forLoop_map (fun ρ : Env R _ => Env.append ρ δ)
      (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat) (fun i ρ => (body.eval c (i, ρ)).2)
      (fun i ρ' => ((body.subst σ).eval c' (i, ρ')).2)
      (fun i ρ => (congrArg Prod.snd (ih (i, ρ))).symm) ρ).symm
  | store b i e => intro ρ; rfl

/-- A substituted statement issues the stores of the original, to the renamed buffers. -/
theorem Stmt.Lemmas.writes_subst (h : σ.Agree c c' δ) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ ρ : Env R Γ, (s.subst σ).writes c' (Env.append ρ δ) = (s.writes c ρ).map σ.mapWrite := by
  induction s with
  | skip => intro ρ; rfl
  | seq a b iha ihb =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, iha, ihb, Stmt.Lemmas.eval_subst h, List.map_append]
  | assign v e => intro ρ; rfl
  | setComp v k e => intro ρ; rfl
  | letMut e rest ih =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, Expr.Lemmas.eval_subst h]
    exact ih (e.eval c ρ, ρ)
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, Expr.Lemmas.eval_subst h, iht, ihe]
    cases k.eval c ρ <;> rfl
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, Expr.Lemmas.eval_subst h]
    have key := NumLean.KernelLang.Lemmas.forLoop_map
      (fun st : Env R _ × List (Write R S.outs) => (Env.append st.1 δ, st.2.map σ.mapWrite))
      (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat)
      (fun i (st : Env R _ × List (Write R S.outs)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
      (fun i (st : Env R _ × List (Write R S'.outs)) =>
        (((body.subst σ).eval c' (i, st.1)).2, st.2 ++ (body.subst σ).writes c' (i, st.1)))
      (fun i st => by
        have e1 := congrArg Prod.snd (Stmt.Lemmas.eval_subst h body (i, st.1))
        have e2 := ih (i, st.1)
        exact Prod.ext e1.symm (by rw [List.map_append]; exact congrArg (_ ++ ·) e2.symm)) (ρ, [])
    exact (congrArg Prod.snd key).symm
  | store b i e =>
    intro ρ
    simp only [Stmt.subst, Stmt.writes, Expr.Lemmas.eval_subst h, Subst.mapWrite, List.map]

/-- **The statement of a body that assigns its result** leaves the locals the statements of the body leave, and
the outer locals with the value of the body in `dst`. -/
theorem Body.Lemmas.eval_toAssign (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) {Γ : List Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, (b.toAssign σ dst).eval c' (Env.append ρ δ)
      = Env.append (b.locals c ρ) (δ.set dst (b.eval c ρ)) := by
  induction b with
  | ret e =>
    intro ρ
    simp only [Body.toAssign, Stmt.eval, Body.locals, Body.eval, Expr.Lemmas.eval_subst h,
      Env.Lemmas.set_append_inr]
  | letMut e rest ih =>
    intro ρ
    simp only [Body.toAssign, Stmt.eval, Body.locals, Body.eval, Expr.Lemmas.eval_subst h]
    exact congrArg Prod.snd (ih dst (e.eval c ρ, ρ))
  | seq s rest ih =>
    intro ρ
    simp only [Body.toAssign, Stmt.eval, Body.locals, Body.eval, Stmt.Lemmas.eval_subst h, ih]

/-- The statement of a body without locals of its own that assigns its result: the outer locals with the value
of the body in `dst`. -/
theorem Body.Lemmas.eval_toAssign_nil (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    (b.toAssign σ dst).eval c' δ = δ.set dst (b.eval c ()) :=
  Body.Lemmas.eval_toAssign h dst b ()

/-- The statement of a body that assigns its result issues the stores of the statements of the body, to the
renamed buffers. -/
theorem Body.Lemmas.writes_toAssign (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) {Γ : List Ty}
    (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, (b.toAssign σ dst).writes c' (Env.append ρ δ) = (b.writes c ρ).map σ.mapWrite := by
  induction b with
  | ret e => intro ρ; rfl
  | letMut e rest ih =>
    intro ρ
    simp only [Body.toAssign, Stmt.writes, Body.writes, Expr.Lemmas.eval_subst h]
    exact ih dst (e.eval c ρ, ρ)
  | seq s rest ih =>
    intro ρ
    simp only [Body.toAssign, Stmt.writes, Body.writes, Stmt.Lemmas.eval_subst h,
      Stmt.Lemmas.writes_subst h, ih, List.map_append]

/-- The statement of a body without locals of its own that assigns its result issues the stores of the body, to
the renamed buffers. -/
theorem Body.Lemmas.writes_toAssign_nil (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    (b.toAssign σ dst).writes c' δ = (b.writes c ()).map σ.mapWrite :=
  Body.Lemmas.writes_toAssign h dst b ()

end NumLean.KernelLang
