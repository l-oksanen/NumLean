module

public import NumLean.Kernel.IR.Internal.SubstAt
public import NumLean.Kernel.IR.Internal.SubstLemmas
public import NumLean.Kernel.IR.AxesLemmas

/-!
# Substituting the position does not change the meaning

The lemmas of `IR/Internal/SubstLemmas.lean` for a substitution that also replaces the position in the launch
(`SubstAt`, `IR/Internal/SubstAt.lean`). For contexts and outer locals that agree along `σ`
(`SubstAt.Agree σ c c' δ`: the expressions of `σ` compute in `c'` the parameters **and the position** of `c`):

* `Expr.Lemmas.eval_substAt`, `Stmt.Lemmas.eval_substAt`: a substituted expression computes what the original
  computes in `c`, and a substituted statement leaves the locals the original leaves, the outer locals
  untouched;
* `Stmt.Lemmas.writes_substAt`: a substituted statement issues the stores of the original, to the renamed
  buffers;
* `Body.Lemmas.eval_toAssignAt`, `writes_toAssignAt`, and `eval_toAssignAt_nil`, `writes_toAssignAt_nil`: the
  statement of a body that assigns its result;
* `Subst.Lemmas.agree_toAt`, `Expr.Lemmas.substAt_toAt`, `Stmt.Lemmas.substAt_toAt`,
  `Body.Lemmas.toAssignAt_toAt`: the substitution that keeps the position is `Subst`;
* `Expr.Lemmas.eval_axisStrideE`, `Expr.Lemmas.eval_gaxisAt`: the index along an axis of the item at a position
  given by an expression;
* `SubstAt.Lemmas.agree_atItem`: **a tree placed at the item `g`** (`Subst.atItem σ g`) agrees with the context
  whose position is the value of `g`, in the same launch grid.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {Δ : List Ty} {c : Ctx R S} {c' : Ctx R S'} {δ : Env R Δ}

section At

variable {σ : SubstAt S S' Δ}

/-- **A tree substituted at another position computes what the original computes at that position.** -/
theorem Expr.Lemmas.eval_substAt (h : σ.Agree c c' δ) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    (e.substAt σ).eval c' (Env.append ρ δ) = e.eval c ρ := by
  induction e with
  | param v =>
    simp only [Expr.substAt, Expr.eval]
    rw [Expr.Lemmas.eval_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ), h.param]
  | gid =>
    simp only [Expr.substAt, Expr.eval]
    rw [Expr.Lemmas.eval_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ), h.gid]
  | gaxis r k =>
    simp only [Expr.substAt, Expr.eval]
    rw [Expr.Lemmas.eval_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ), h.gaxis]
  | odim k =>
    simp only [Expr.substAt, Expr.eval]
    rw [Expr.Lemmas.eval_rename (ρ := δ) (fun w => Env.Lemmas.get_append_inr Γ w ρ δ), h.odim]
  | _ => simp only [Expr.substAt, Expr.eval, Env.Lemmas.get_append_inl, h.buf, *]

/-- A substituted statement leaves the locals the original leaves, and the outer locals as they were. -/
theorem Stmt.Lemmas.eval_substAt (h : σ.Agree c c' δ) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ ρ : Env R Γ, (s.substAt σ).eval c' (Env.append ρ δ) = Env.append (s.eval c ρ) δ := by
  induction s with
  | skip => intro ρ; rfl
  | seq a b iha ihb => intro ρ; simp only [Stmt.substAt, Stmt.eval, iha, ihb]
  | assign v e =>
    intro ρ
    simp only [Stmt.substAt, Stmt.eval, Expr.Lemmas.eval_substAt h, Env.Lemmas.set_append_inl]
  | setComp v k e =>
    intro ρ
    simp only [Stmt.substAt, Stmt.eval, Expr.Lemmas.eval_substAt h, Env.Lemmas.get_append_inl,
      Env.Lemmas.set_append_inl]
  | letMut e rest ih =>
    intro ρ
    simp only [Stmt.substAt, Stmt.eval, Expr.Lemmas.eval_substAt h]
    exact congrArg Prod.snd (ih (e.eval c ρ, ρ))
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.substAt, Stmt.eval, Expr.Lemmas.eval_substAt h, iht, ihe]
    cases k.eval c ρ <;> rfl
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.substAt, Stmt.eval, Expr.Lemmas.eval_substAt h]
    exact (NumLean.KernelLang.Lemmas.forLoop_map (fun ρ : Env R _ => Env.append ρ δ)
      (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat) (fun i ρ => (body.eval c (i, ρ)).2)
      (fun i ρ' => ((body.substAt σ).eval c' (i, ρ')).2)
      (fun i ρ => (congrArg Prod.snd (ih (i, ρ))).symm) ρ).symm
  | store b i e => intro ρ; rfl

/-- A substituted statement issues the stores of the original, to the renamed buffers. -/
theorem Stmt.Lemmas.writes_substAt (h : σ.Agree c c' δ) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ ρ : Env R Γ, (s.substAt σ).writes c' (Env.append ρ δ) = (s.writes c ρ).map σ.toSubst.mapWrite := by
  induction s with
  | skip => intro ρ; rfl
  | seq a b iha ihb =>
    intro ρ
    simp only [Stmt.substAt, Stmt.writes, iha, ihb, Stmt.Lemmas.eval_substAt h, List.map_append]
  | assign v e => intro ρ; rfl
  | setComp v k e => intro ρ; rfl
  | letMut e rest ih =>
    intro ρ
    simp only [Stmt.substAt, Stmt.writes, Expr.Lemmas.eval_substAt h]
    exact ih (e.eval c ρ, ρ)
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.substAt, Stmt.writes, Expr.Lemmas.eval_substAt h, iht, ihe]
    cases k.eval c ρ <;> rfl
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.substAt, Stmt.writes, Expr.Lemmas.eval_substAt h]
    have key := NumLean.KernelLang.Lemmas.forLoop_map
      (fun st : Env R _ × List (Write R S.outs) => (Env.append st.1 δ, st.2.map σ.toSubst.mapWrite))
      (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat)
      (fun i (st : Env R _ × List (Write R S.outs)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
      (fun i (st : Env R _ × List (Write R S'.outs)) =>
        (((body.substAt σ).eval c' (i, st.1)).2, st.2 ++ (body.substAt σ).writes c' (i, st.1)))
      (fun i st => by
        have e1 := congrArg Prod.snd (Stmt.Lemmas.eval_substAt h body (i, st.1))
        have e2 := ih (i, st.1)
        exact Prod.ext e1.symm (by rw [List.map_append]; exact congrArg (_ ++ ·) e2.symm)) (ρ, [])
    exact (congrArg Prod.snd key).symm
  | store b i e =>
    intro ρ
    simp only [Stmt.substAt, Stmt.writes, Expr.Lemmas.eval_substAt h, Subst.mapWrite, List.map]

/-- **The statement of a body that assigns its result** leaves the locals the statements of the body leave, and
the outer locals with the value of the body in `dst`. -/
theorem Body.Lemmas.eval_toAssignAt (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) {Γ : List Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, (b.toAssignAt σ dst).eval c' (Env.append ρ δ)
      = Env.append (b.locals c ρ) (δ.set dst (b.eval c ρ)) := by
  induction b with
  | ret e =>
    intro ρ
    simp only [Body.toAssignAt, Stmt.eval, Body.locals, Body.eval, Expr.Lemmas.eval_substAt h,
      Env.Lemmas.set_append_inr]
  | letMut e rest ih =>
    intro ρ
    simp only [Body.toAssignAt, Stmt.eval, Body.locals, Body.eval, Expr.Lemmas.eval_substAt h]
    exact congrArg Prod.snd (ih dst (e.eval c ρ, ρ))
  | seq s rest ih =>
    intro ρ
    simp only [Body.toAssignAt, Stmt.eval, Body.locals, Body.eval, Stmt.Lemmas.eval_substAt h, ih]

/-- The statement of a body without locals of its own that assigns its result: the outer locals with the value
of the body in `dst`. -/
theorem Body.Lemmas.eval_toAssignAt_nil (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    (b.toAssignAt σ dst).eval c' δ = δ.set dst (b.eval c ()) :=
  Body.Lemmas.eval_toAssignAt h dst b ()

/-- The statement of a body that assigns its result issues the stores of the statements of the body, to the
renamed buffers. -/
theorem Body.Lemmas.writes_toAssignAt (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) {Γ : List Ty}
    (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, (b.toAssignAt σ dst).writes c' (Env.append ρ δ) = (b.writes c ρ).map σ.toSubst.mapWrite := by
  induction b with
  | ret e => intro ρ; rfl
  | letMut e rest ih =>
    intro ρ
    simp only [Body.toAssignAt, Stmt.writes, Body.writes, Expr.Lemmas.eval_substAt h]
    exact ih dst (e.eval c ρ, ρ)
  | seq s rest ih =>
    intro ρ
    simp only [Body.toAssignAt, Stmt.writes, Body.writes, Stmt.Lemmas.eval_substAt h,
      Stmt.Lemmas.writes_substAt h, ih, List.map_append]

/-- The statement of a body without locals of its own that assigns its result issues the stores of the body, to
the renamed buffers. -/
theorem Body.Lemmas.writes_toAssignAt_nil (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    (b.toAssignAt σ dst).writes c' δ = (b.writes c ()).map σ.toSubst.mapWrite :=
  Body.Lemmas.writes_toAssignAt h dst b ()
end At

/-! ### The substitution that keeps the position -/

/-- A substitution that keeps the position agrees where the substitution of the parameters does. -/
theorem Subst.Lemmas.agree_toAt {σ : Subst S S' Δ} (h : σ.Agree c c' δ) : σ.toAt.Agree c c' δ where
  param := h.param
  buf := h.buf
  gid := by show ((c'.gid : Nat) : Int) = _; rw [h.gid]
  gaxis r k := by show ((axisIndex c'.odims c'.gid r k : Nat) : Int) = _; rw [h.gid, h.odims]
  odim k := by show ((c'.odims.getD k 1 : Nat) : Int) = _; rw [h.odims]

/-- Substituting along the substitution that keeps the position is `Expr.subst`. -/
theorem Expr.Lemmas.substAt_toAt (σ : Subst S S' Δ) {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) :
    e.substAt σ.toAt = e.subst σ := by
  induction e <;> first | rfl | (simp only [Expr.substAt, Expr.subst, *]; done) | (simp only [Expr.substAt, Expr.subst, *]; rfl)

/-- Substituting a statement along the substitution that keeps the position is `Stmt.subst`. -/
theorem Stmt.Lemmas.substAt_toAt (σ : Subst S S' Δ) {Γ : List Ty} (s : Stmt S Γ) :
    s.substAt σ.toAt = s.subst σ := by
  induction s <;> first
    | (simp only [Stmt.substAt, Stmt.subst, Expr.Lemmas.substAt_toAt, *]; done)
    | (simp only [Stmt.substAt, Stmt.subst, Expr.Lemmas.substAt_toAt, *]; rfl)

/-- The statement of a body along the substitution that keeps the position is `Body.toAssign`. -/
theorem Body.Lemmas.toAssignAt_toAt (σ : Subst S S' Δ) {τ : Ty} (dst : Var Δ τ) {Γ : List Ty} (b : Body S Γ τ) :
    b.toAssignAt σ.toAt dst = b.toAssign σ dst := by
  induction b <;>
    simp only [Body.toAssignAt, Body.toAssign, Expr.Lemmas.substAt_toAt, Stmt.Lemmas.substAt_toAt, *]

/-! ### A tree at another item -/

/-- The value of the stride of an axis of the launch. -/
theorem Expr.Lemmas.eval_axisStrideE {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (r k : Nat) :
    (Expr.axisStrideE (S := S) (Γ := Γ) r k).eval c ρ = ((axisStride c.odims r k : Nat) : Int) := by
  have key : ∀ (l : List Nat) (acc : Expr S Γ .int) (A : Nat), acc.eval c ρ = (A : Int) →
      (l.foldl (fun acc l => Expr.ibin .mul acc (.odim l)) acc).eval c ρ
        = ((l.foldl (fun acc l => acc * c.odims.getD l 1) A : Nat) : Int) := by
    intro l
    induction l with
    | nil => intro acc A h; exact h
    | cons a l ih =>
      intro acc A h
      refine ih _ _ ?_
      simp only [Expr.eval, IBin.eval, h]
      push_cast
      rfl
  exact key _ _ 1 rfl

/-- **The value of `Expr.gaxisAt`**: the index along the axis `k` of the item at the position that `g`
computes. -/
theorem Expr.Lemmas.eval_gaxisAt {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (g : Expr S Γ .int) (i : Nat)
    (hg : g.eval c ρ = (i : Int)) (r k : Nat) :
    (Expr.gaxisAt g r k).eval c ρ = ((axisIndex c.odims i r k : Nat) : Int) := by
  unfold Expr.gaxisAt axisIndex
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk]
    simp only [Expr.eval, IBin.eval, hg, Expr.Lemmas.eval_axisStrideE]
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    norm_cast
  · rw [ite_eq_right hk, ite_eq_right hk]
    simp only [Expr.eval, IBin.eval, hg, Expr.Lemmas.eval_axisStrideE]
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    norm_cast

/-- **A tree placed at the item `g` agrees with the context at that item**: when the parameters and the buffers
agree along `σ`, the two contexts have the same launch grid, and `g` computes in `c'` the position of `c`. The
position of `c'` itself is free: it is the work item that evaluates the tree. -/
theorem SubstAt.Lemmas.agree_atItem {σ : Subst S S' Δ} (g : Expr S' Δ .int)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).eval c' δ = c.params.get v)
    (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), c'.bufs.get (σ.buf b) = c.bufs.get b)
    (hodims : c'.odims = c.odims) (hg : g.eval c' δ = (c.gid : Int)) : (σ.atItem g).Agree c c' δ where
  param := hparam
  buf := hbuf
  gid := hg
  gaxis r k := by
    show (Expr.gaxisAt g r k).eval c' δ = _
    rw [Expr.Lemmas.eval_gaxisAt c' δ g c.gid hg, hodims]
  odim k := by show ((c'.odims.getD k 1 : Nat) : Int) = _; rw [hodims]

end NumLean.KernelLang
