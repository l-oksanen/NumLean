/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Subst
public import NumLean.Kernel.IR.Internal.Subst

/-!
# Substitution: what is true about it

The theorems about `IR/Subst.lean`; the long proofs are in `IR/Internal/Subst.lean`. In what follows
`h : σ.Agree c c' δ`: the expressions of `σ` compute, in the context `c'` with the outer locals `δ`, the
parameters and the position of the context `c`, and the renamed buffers are the buffers of `c`.

**The traversal** (`Expr.substWith var σ`):

* `Expr.Lemmas.eval_substWith`, `loads_substWith`, `mem_loadBufs_substWith`: the value, the loads and the buffers
  that occur (`Expr.loadBufs`, the syntax) of an expression whose leaves are replaced;
* `Expr.Lemmas.eval_rename`, `loads_rename`, `mem_loadBufs_rename`; `Expr.Lemmas.eval_inst`, `loads_inst`,
  `mem_loadBufs_inst`: renamed and instantiated locals;
* `Subst.Lemmas.agree_id`: the substitution that changes nothing agrees with every context.

**A tree placed in front of the outer locals** (`Expr.subst`, `Stmt.subst`, `Body.toAssign`, `Body.toStore`):

* `Expr.Lemmas.eval_subst`, `Stmt.Lemmas.eval_subst`, `Stmt.Lemmas.writes_subst`: a substituted tree computes
  what the original computes in `c`, leaves the outer locals untouched, and issues the stores of the original to
  the renamed buffers;
* `Body.Lemmas.eval_toAssign`, `writes_toAssign` (and `_nil`): the statement of a body that assigns its result;
  `Body.Lemmas.writes_toStore` (and `_nil`): the statement of a body that stores its result at the position of `c`;
* `Expr.Lemmas.loads_subst`, `mem_loadBufs_subst`, `Stmt.Lemmas.loads_subst`, `Stmt.Lemmas.loop_states_subst`,
  `Body.Lemmas.loads_toAssign` (and `_nil`), `Body.Lemmas.loads_toStore` (and `_nil`): the loads of a substituted tree are the
  loads of the original through the renaming of the buffers, the loads of the expressions of the parameters and
  the loads of the expressions of the position (`Subst.PosLoads`).

**Substitutions:**

* `Expr.Lemmas.eval_axisStrideOf`, `eval_gaxisOf`, `loads_axisStrideOf`, `loads_gaxisOf`: the index along an
  axis of an item of a launch whose extents are expressions;
* `Subst.Lemmas.agree_atItemOf`, `posLoads_atItemOf`: **a tree placed at the item `g` of a launch with the extents
  `od`** agrees with the context at that item of that launch, and its position loads what `g` and `od` load;
* `Subst.Lemmas.agree_front`, `loadsIn_front`: the substitution into a signature with more parameters and buffers
  in front (`Subst.front`).

The variables and environments of two lists (`Env.Lemmas.get_append_inl`, …) are in `IR/EvalLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {Δ : List Ty}

/-! ### The traversal -/

/-- **An expression whose leaves are replaced computes what the original computes**, when the expression of every
local computes the local and the substitution agrees. -/
theorem Expr.Lemmas.eval_substWith {c : Ctx R S} {c' : Ctx R S'} {Γ Γ' : List Ty}
    {var : {τ : Ty} → Var Γ τ → Expr S' Γ' τ} {σ : Subst S S' Γ'} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (hvar : ∀ {τ : Ty} (v : Var Γ τ), (var v).eval c' ρ' = ρ.get v) (h : σ.Agree c c' ρ') {τ : Ty}
    (e : Expr S Γ τ) : (e.substWith var σ).eval c' ρ' = e.eval c ρ :=
  Expr.Internal.eval_substWith hvar h e

/-- **The loads of an expression whose leaves are replaced satisfy `P'`** when the loads of the original satisfy
`P`, `P` implies `P'` on the renamed buffer, and the loads of the replacing expressions satisfy `P'`. -/
theorem Expr.Lemmas.loads_substWith {c : Ctx R S} {c' : Ctx R S'} {Γ Γ' : List Ty}
    {var : {τ : Ty} → Var Γ τ → Expr S' Γ' τ} {σ : Subst S S' Γ'} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (hvar : ∀ {τ : Ty} (v : Var Γ τ), (var v).eval c' ρ' = ρ.get v) (h : σ.Agree c c' ρ')
    {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {P' : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop}
    (hP : ∀ {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int), P b i → P' (σ.buf b) i)
    (hvarL : ∀ {τ : Ty} (v : Var Γ τ), (var v).Loads P' c' ρ')
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).Loads P' c' ρ') (hpos : σ.PosLoads P' c' ρ')
    {τ : Ty} (e : Expr S Γ τ) : e.Loads P c ρ → (e.substWith var σ).Loads P' c' ρ' :=
  Expr.Internal.loads_substWith hvar h hP hvarL hparam hpos e

/-- **A buffer that occurs in an expression whose leaves are replaced** is in `L`, when `L` has the renamed buffer
of every buffer of the original and the buffers of the replacing expressions. -/
theorem Expr.Lemmas.mem_loadBufs_substWith {Γ Γ' : List Ty} (var : {τ : Ty} → Var Γ τ → Expr S' Γ' τ)
    (σ : Subst S S' Γ') (L : List Nat) (hvar : ∀ {τ : Ty} (v : Var Γ τ), ∀ b ∈ (var v).loadBufs, b ∈ L)
    (hσ : σ.LoadsIn L) {τ : Ty} (e : Expr S Γ τ)
    (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), b.idx ∈ e.loadBufs → (σ.buf b).idx ∈ L) :
    ∀ b ∈ (e.substWith var σ).loadBufs, b ∈ L :=
  Expr.Internal.mem_loadBufs_substWith var σ L hvar hσ e hbuf

/-- The substitution that changes nothing agrees with every context. -/
theorem Subst.Lemmas.agree_id (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) : (Subst.id S Γ).Agree c c ρ :=
  Subst.Internal.agree_id c ρ

variable {c : Ctx R S} {c' : Ctx R S'} {δ : Env R Δ}

/-- An expression with renamed locals computes what the original computes, on locals in which every renamed
variable has the value of the original one. -/
theorem Expr.Lemmas.eval_rename {Γ Γ' : List Ty} {r : {τ : Ty} → Var Γ τ → Var Γ' τ} {ρ : Env R Γ}
    {ρ' : Env R Γ'} (h : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (r v) = ρ.get v) {τ : Ty} (e : Expr S Γ τ) :
    (e.rename r).eval c ρ' = e.eval c ρ :=
  Expr.Internal.eval_rename h e

/-- An expression with renamed locals loads what the original loads. -/
theorem Expr.Lemmas.loads_rename {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {Γ Γ' : List Ty}
    {r : {τ : Ty} → Var Γ τ → Var Γ' τ} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (h : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (r v) = ρ.get v) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.rename r).Loads P c ρ' :=
  Expr.Internal.loads_rename h e

/-- The buffers that occur in an expression with renamed locals occur in the original. -/
theorem Expr.Lemmas.mem_loadBufs_rename {Γ Γ' : List Ty} (r : {τ : Ty} → Var Γ τ → Var Γ' τ) {τ : Ty}
    (e : Expr S Γ τ) : ∀ b ∈ (e.rename r).loadBufs, b ∈ e.loadBufs :=
  Expr.Internal.mem_loadBufs_rename r e

/-- **An instantiated expression computes what the original computes**, on locals in which every variable has
the value of the expression it is replaced by. -/
theorem Expr.Lemmas.eval_inst {Γ Γ' : List Ty} {f : {τ : Ty} → Var Γ τ → Expr S Γ' τ}
    {ρ : Env R Γ} {ρ' : Env R Γ'} (h : ∀ {τ : Ty} (v : Var Γ τ), (f v).eval c ρ' = ρ.get v) {τ : Ty}
    (e : Expr S Γ τ) : (e.inst f).eval c ρ' = e.eval c ρ :=
  Expr.Internal.eval_substWith h (Subst.Internal.agree_id c ρ') e

/-- **The loads of an instantiated expression satisfy `P`** when the loads of the original do (on the values of
the expressions of the locals) and the loads of the expressions of the locals do. -/
theorem Expr.Lemmas.loads_inst {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {Γ Γ' : List Ty}
    {f : {τ : Ty} → Var Γ τ → Expr S Γ' τ} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (h : ∀ {τ : Ty} (v : Var Γ τ), (f v).eval c ρ' = ρ.get v)
    (hf : ∀ {τ : Ty} (v : Var Γ τ), (f v).Loads P c ρ') {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.inst f).Loads P c ρ' :=
  Expr.Internal.loads_substWith h (Subst.Internal.agree_id c ρ') (fun _ _ hb => hb) hf (fun _ => trivial)
    ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩ e

/-- **A buffer that occurs in an instantiated expression** occurs in the original, or in the expression of a
local (`L`: a list that has the buffers of those expressions). -/
theorem Expr.Lemmas.mem_loadBufs_inst {Γ Γ' : List Ty} (f : {τ : Ty} → Var Γ τ → Expr S Γ' τ) (L : List Nat)
    (hf : ∀ {τ : Ty} (v : Var Γ τ), ∀ b ∈ (f v).loadBufs, b ∈ L) {τ : Ty} (e : Expr S Γ τ) :
    ∀ b ∈ (e.inst f).loadBufs, b ∈ e.loadBufs ∨ b ∈ L := by
  intro b hb
  refine List.mem_append.mp (Expr.Internal.mem_loadBufs_substWith f (Subst.id S Γ') (e.loadBufs ++ L)
    (fun v b hb => List.mem_append_right _ (hf v b hb)) ⟨?_, ?_, ?_, ?_⟩ e
    (fun b hb => List.mem_append_left _ hb) b hb) <;> intros <;> simp_all [Subst.id, Expr.loadBufs]

/-! ### A tree placed in front of the outer locals -/

variable {σ : Subst S S' Δ}

/-- **A substituted expression computes what the original computes.** -/
theorem Expr.Lemmas.eval_subst (h : σ.Agree c c' δ) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    (e.subst σ).eval c' (Env.append ρ δ) = e.eval c ρ :=
  Expr.Internal.eval_subst h ρ e

/-- **The loads of a substituted expression satisfy `P'`** when the loads of the original satisfy `P`, a load
that satisfies `P` satisfies `P'` on the renamed buffer, and the loads of the expression of every parameter
and of the position (`Subst.PosLoads`) satisfy `P'`. -/
theorem Expr.Lemmas.loads_subst (h : σ.Agree c c' δ)
    {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {P' : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop}
    (hP : ∀ {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int), P b i → P' (σ.buf b) i)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).Loads P' c' δ) (hpos : σ.PosLoads P' c' δ)
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.subst σ).Loads P' c' (Env.append ρ δ) :=
  Expr.Internal.loads_subst h hP hparam hpos ρ e

/-- **A buffer that occurs in a substituted expression** is in `L`, when `L` has the renamed buffer of every
buffer of the original and the buffers of the expressions of `σ` (`Subst.LoadsIn`). -/
theorem Expr.Lemmas.mem_loadBufs_subst (σ : Subst S S' Δ) (L : List Nat) (hσ : σ.LoadsIn L) {Γ : List Ty}
    {τ : Ty} (e : Expr S Γ τ) (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), b.idx ∈ e.loadBufs → (σ.buf b).idx ∈ L) :
    ∀ b ∈ (e.subst σ).loadBufs, b ∈ L :=
  Expr.Internal.mem_loadBufs_subst σ L hσ e hbuf

/-- **A substituted statement leaves the locals the original leaves, and the outer locals as they were.** -/
theorem Stmt.Lemmas.eval_subst (h : σ.Agree c c' δ) {Γ : List Ty} (s : Stmt S Γ) (ρ : Env R Γ) :
    (s.subst σ).eval c' (Env.append ρ δ) = Env.append (s.eval c ρ) δ :=
  Stmt.Internal.eval_subst h s ρ

/-- **A substituted statement issues the stores of the original, to the renamed buffers.** -/
theorem Stmt.Lemmas.writes_subst (h : σ.Agree c c' δ) {Γ : List Ty} (s : Stmt S Γ) (ρ : Env R Γ) :
    (s.subst σ).writes c' (Env.append ρ δ) = (s.writes c ρ).map σ.mapWrite :=
  Stmt.Internal.writes_subst h s ρ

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
  Stmt.Internal.loop_states_subst h body lo n ρ

/-- **The loads of a substituted statement satisfy `P'`** when the loads of the original satisfy `P`. The
substituted statement runs after the stores `ws0`; a load of the original after the stores `ws` is a load of the
substituted statement after `ws0` and the renamed `ws`, so there `P` has to imply `P'` on the renamed buffer and
the loads of the expressions of the parameters and of the position have to satisfy `P'`. -/
theorem Stmt.Lemmas.loads_subst (h : σ.Agree c c' δ)
    {P : List (Write R S.outs) → {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P ws b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {Γ : List Ty} (s : Stmt S Γ) (ρ : Env R Γ) (ws : List (Write R S.outs)) :
    s.Loads P c ρ ws → (s.subst σ).Loads P' c' (Env.append ρ δ) (ws0 ++ ws.map σ.mapWrite) :=
  Stmt.Internal.loads_subst h ws0 hP hparam hpos s ρ ws

/-- **The statement of a body that assigns its result** leaves the locals the statements of the body leave, and
the outer locals with the value of the body in `dst`. -/
theorem Body.Lemmas.eval_toAssign (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) {Γ : List Ty} (b : Body S Γ τ)
    (ρ : Env R Γ) :
    (b.toAssign σ dst).eval c' (Env.append ρ δ) = Env.append (b.locals c ρ) (δ.set dst (b.eval c ρ)) :=
  Body.Internal.eval_toAssign h dst b ρ

/-- The statement of a body without locals of its own that assigns its result: the outer locals with the value
of the body in `dst`. -/
theorem Body.Lemmas.eval_toAssign_nil (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    (b.toAssign σ dst).eval c' δ = δ.set dst (b.eval c ()) :=
  Body.Internal.eval_toAssign h dst b ()

/-- The statement of a body that assigns its result issues the stores of the statements of the body, to the
renamed buffers. -/
theorem Body.Lemmas.writes_toAssign (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) {Γ : List Ty}
    (b : Body S Γ τ) (ρ : Env R Γ) :
    (b.toAssign σ dst).writes c' (Env.append ρ δ) = (b.writes c ρ).map σ.mapWrite :=
  Body.Internal.writes_toAssign h dst b ρ

/-- The statement of a body without locals of its own that assigns its result issues the stores of the body, to
the renamed buffers. -/
theorem Body.Lemmas.writes_toAssign_nil (h : σ.Agree c c' δ) {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    (b.toAssign σ dst).writes c' δ = (b.writes c ()).map σ.mapWrite :=
  Body.Internal.writes_toAssign h dst b ()

/-- **The statement of a body that stores its result** issues the stores of the statements of the body, to the
renamed buffers, then the store of the value of the body at the position of `c`. -/
theorem Body.Lemmas.writes_toStore (h : σ.Agree c c' δ) {τ : Ty} (o : Var S'.outs τ) {Γ : List Ty}
    (b : Body S Γ τ) (ρ : Env R Γ) :
    (b.toStore σ o).writes c' (Env.append ρ δ)
      = (b.writes c ρ).map σ.mapWrite ++ [{ target := o, idx := (c.gid : Int), val := b.eval c ρ }] :=
  Body.Internal.writes_toStore h o b ρ

/-- The statement of a body without locals of its own that stores its result. -/
theorem Body.Lemmas.writes_toStore_nil (h : σ.Agree c c' δ) {τ : Ty} (o : Var S'.outs τ) (b : Body S [] τ) :
    (b.toStore σ o).writes c' δ
      = (b.writes c ()).map σ.mapWrite ++ [{ target := o, idx := (c.gid : Int), val := b.eval c () }] :=
  Body.Internal.writes_toStore h o b ()

/-- **The loads of the statement of a body that assigns its result satisfy `P'`** when the loads of the body
satisfy `P`. The statement runs after the stores `ws0`; whatever stores `ws` of the body come before a load, `P`
has to imply `P'` after `ws0` and the renamed `ws` on the renamed buffer, and the loads of the expressions of the
parameters and of the position have to satisfy `P'` there. -/
theorem Body.Lemmas.loads_toAssign (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {τ : Ty} (dst : Var Δ τ) {Γ : List Ty} (b : Body S Γ τ) (ρ : Env R Γ) :
    b.Loads P c ρ → (b.toAssign σ dst).Loads P' c' (Env.append ρ δ) ws0 :=
  Body.Internal.loads_toAssign h ws0 hP hparam hpos dst b ρ

/-- The loads of the statement of a body without locals of its own that assigns its result satisfy `P'` when the
loads of the body satisfy `P`. -/
theorem Body.Lemmas.loads_toAssign_nil (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {τ : Ty} (dst : Var Δ τ) (b : Body S [] τ) :
    b.Loads P c () → (b.toAssign σ dst).Loads P' c' δ ws0 :=
  Body.Internal.loads_toAssign h ws0 hP hparam hpos dst b ()

/-- **The loads of the statement of a body that stores its result satisfy `P'`** when the loads of the body
satisfy `P`, under the hypotheses of `Body.Lemmas.loads_toAssign` (the position of the store loads what the
expression of the position loads). -/
theorem Body.Lemmas.loads_toStore (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {τ : Ty} (o : Var S'.outs τ) {Γ : List Ty} (b : Body S Γ τ) (ρ : Env R Γ) :
    b.Loads P c ρ → (b.toStore σ o).Loads P' c' (Env.append ρ δ) ws0 :=
  Body.Internal.loads_toStore h ws0 hP hparam hpos o b ρ

/-- The loads of the statement of a body without locals of its own that stores its result. -/
theorem Body.Lemmas.loads_toStore_nil (h : σ.Agree c c' δ) {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop}
    {P' : List (Write R S'.outs) → {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop} (ws0 : List (Write R S'.outs))
    (hP : ∀ (ws : List (Write R S.outs)) {σ₁ : Ty} (b : Var S.bufs σ₁) (i : Int),
      P b i → P' (ws0 ++ ws.map σ.mapWrite) (σ.buf b) i)
    (hparam : ∀ (ws : List (Write R S.outs)) {τ : Ty} (v : Var S.params τ),
      (σ.param v).Loads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    (hpos : ∀ ws : List (Write R S.outs), σ.PosLoads (P' (ws0 ++ ws.map σ.mapWrite)) c' δ)
    {τ : Ty} (o : Var S'.outs τ) (b : Body S [] τ) :
    b.Loads P c () → (b.toStore σ o).Loads P' c' δ ws0 :=
  Body.Internal.loads_toStore h ws0 hP hparam hpos o b ()

/-! ### A tree at an item of a launch with given extents -/

/-- The value of the stride of an axis of a launch whose extents are the expressions `od`, which compute the
extents `dims`. -/
theorem Expr.Lemmas.eval_axisStrideOf {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (od : Nat → Expr S Γ .int)
    (dims : List Nat) (ho : ∀ k : Nat, (od k).eval c ρ = ((dims.getD k 1 : Nat) : Int)) (r k : Nat) :
    (Expr.axisStrideOf od r k).eval c ρ = ((axisStride dims r k : Nat) : Int) :=
  Expr.Internal.eval_axisStrideOf c ρ od dims ho r k

/-- **The value of `Expr.gaxisOf`**: the index along the axis `k` of the item at the position that `g`
computes, in the launch with the extents that `od` computes. -/
theorem Expr.Lemmas.eval_gaxisOf {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (g : Expr S Γ .int)
    (od : Nat → Expr S Γ .int) (i : Nat) (dims : List Nat) (hg : g.eval c ρ = (i : Int))
    (ho : ∀ k : Nat, (od k).eval c ρ = ((dims.getD k 1 : Nat) : Int)) (r k : Nat) :
    (Expr.gaxisOf g od r k).eval c ρ = ((axisIndex dims i r k : Nat) : Int) :=
  Expr.Internal.eval_gaxisOf c ρ g od i dims hg ho r k

/-- The stride of an axis loads what the extents load. -/
theorem Expr.Lemmas.loads_axisStrideOf {Γ : List Ty} (P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop)
    (c : Ctx R S) (ρ : Env R Γ) (od : Nat → Expr S Γ .int) (ho : ∀ k : Nat, (od k).Loads P c ρ) (r k : Nat) :
    (Expr.axisStrideOf od r k).Loads P c ρ :=
  Expr.Internal.loads_axisStrideOf P c ρ od ho r k

/-- **`Expr.gaxisOf` loads what the position `g` and the extents `od` load.** -/
theorem Expr.Lemmas.loads_gaxisOf {Γ : List Ty} (P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop) (c : Ctx R S)
    (ρ : Env R Γ) (g : Expr S Γ .int) (od : Nat → Expr S Γ .int) (hg : g.Loads P c ρ)
    (ho : ∀ k : Nat, (od k).Loads P c ρ) (r k : Nat) : (Expr.gaxisOf g od r k).Loads P c ρ :=
  Expr.Internal.loads_gaxisOf P c ρ g od hg ho r k

/-- **A tree placed at the item `g` of a launch with the extents `od` agrees with the context at that item**:
when the parameters and the buffers agree along `σ`, `g` computes in `c'` the position of `c`, and `od`
computes the extents of the launch of `c`. The position and the launch of `c'` are free: `c'` is the work item
that evaluates the tree, in a launch of its own. -/
theorem Subst.Lemmas.agree_atItemOf {σ : Subst S S' Δ} (g : Expr S' Δ .int) (od : Nat → Expr S' Δ .int)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).eval c' δ = c.params.get v)
    (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), c'.bufs.get (σ.buf b) = c.bufs.get b)
    (hg : g.eval c' δ = (c.gid : Int)) (ho : ∀ k : Nat, (od k).eval c' δ = ((c.odims.getD k 1 : Nat) : Int)) :
    (σ.atItemOf g od).Agree c c' δ where
  param := hparam
  buf := hbuf
  gid := hg
  gaxis r k := Expr.Internal.eval_gaxisOf c' δ g od c.gid c.odims hg ho r k
  odim := ho

/-- **The expressions of the position of a tree placed at the item `g` of a launch with the extents `od` load
what `g` and `od` load.** -/
theorem Subst.Lemmas.posLoads_atItemOf (σ : Subst S S' Δ) (g : Expr S' Δ .int) (od : Nat → Expr S' Δ .int)
    (P : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop) (c' : Ctx R S') (δ : Env R Δ) (hg : g.Loads P c' δ)
    (ho : ∀ k : Nat, (od k).Loads P c' δ) : (σ.atItemOf g od).PosLoads P c' δ :=
  ⟨hg, fun r k => Expr.Internal.loads_gaxisOf P c' δ g od hg ho r k, ho⟩

/-! ### A signature with more in front -/

/-- **The substitution into a signature with more in front agrees** with the context that has the parameters
`P` and the buffers `B` in front of those of `c`, at the same position of the same launch. -/
theorem Subst.Lemmas.agree_front {pp pb : List Ty} (po : List Ty) (c : Ctx R S) (P : Env R pp) (B : Bufs R pb)
    (δ : Env R Δ) :
    (Subst.front S pp pb po Δ).Agree c
      ({ params := Env.append P c.params, bufs := Bufs.append B c.bufs, gid := c.gid, odims := c.odims } :
        Ctx R { params := pp ++ S.params, bufs := pb ++ S.bufs, outs := po ++ S.outs }) δ where
  param v := Env.Lemmas.get_append_inr pp v P c.params
  buf b := Bufs.Lemmas.get_append_inr pb b B c.bufs
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

omit [ROps R] in
/-- The expressions of the substitution into a signature with more in front load nothing. -/
theorem Subst.Lemmas.loadsIn_front {pp pb : List Ty} (po : List Ty) (L : List Nat) :
    (Subst.front S pp pb po Δ).LoadsIn L := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [Subst.front, Expr.loadBufs]

end NumLean.KernelLang
