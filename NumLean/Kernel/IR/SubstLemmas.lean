module

public import NumLean.Kernel.IR.Subst
public import NumLean.Kernel.IR.Internal.Inst
public import NumLean.Kernel.IR.Internal.SubstLemmas
public import NumLean.Kernel.IR.Internal.SubstLoadsLemmas
public import NumLean.Kernel.IR.Internal.SubstAtLemmas
public import NumLean.Kernel.IR.Internal.SubstAtLoadsLemmas

/-!
# Substitution: what is true about it

The theorems about `IR/Subst.lean`. A user imports this file, not the `Internal/` modules. The theorems of
the first group are declared and proved in `IR/Internal/SubstLemmas.lean`, `SubstLoadsLemmas.lean`,
`SubstAtLemmas.lean` and `SubstAtLoadsLemmas.lean` under the names users call; a name in the lists below exists
under the namespace given. The theorems about `Expr.inst` and `Subst.atItemOf` are stated here.

**Substituting the parameters** (`σ : Subst S S' Δ`, `h : σ.Agree c c' δ`):

* `Env.Lemmas.get_append_inl`, `get_append_inr`, `set_append_inl`, `set_append_inr`: a variable of one of two
  environments, one after the other;
* `Expr.Lemmas.eval_rename`, `Expr.Lemmas.loads_rename`: an expression with renamed locals;
* `Expr.Lemmas.eval_subst`, `Stmt.Lemmas.eval_subst`, `Stmt.Lemmas.writes_subst`: a substituted tree computes
  what the original computes, leaves the outer locals untouched, and issues the stores of the original to the
  renamed buffers;
* `Body.Lemmas.eval_toAssign`, `writes_toAssign`, `eval_toAssign_nil`, `writes_toAssign_nil`: the statement of a
  body that assigns its result;
* `Expr.Lemmas.loads_subst`, `Stmt.Lemmas.loads_subst`, `Stmt.Lemmas.loop_states_subst`,
  `Body.Lemmas.loads_toAssign`, `loads_toAssign_nil`: the loads of a substituted tree.

**Substituting the position too** (`σ : SubstAt S S' Δ`, `h : σ.Agree c c' δ`):

* `Expr.Lemmas.eval_substAt`, `Stmt.Lemmas.eval_substAt`, `Stmt.Lemmas.writes_substAt`;
* `Body.Lemmas.eval_toAssignAt`, `writes_toAssignAt`, `eval_toAssignAt_nil`, `writes_toAssignAt_nil`;
* `Expr.Lemmas.loads_substAt`, `Stmt.Lemmas.loads_substAt`, `Stmt.Lemmas.loop_states_substAt`,
  `Body.Lemmas.loads_toAssignAt`, `loads_toAssignAt_nil`;
* `Subst.Lemmas.agree_toAt`, `Expr.Lemmas.substAt_toAt`, `Stmt.Lemmas.substAt_toAt`,
  `Body.Lemmas.toAssignAt_toAt`, `SubstAt.Lemmas.posLoads_toAt`: the substitution that keeps the position;
* `Expr.Lemmas.eval_axisStrideE`, `eval_gaxisAt`, `loads_axisStrideE`, `loads_gaxisAt`,
  `SubstAt.Lemmas.agree_atItem`, `posLoads_atItem`: a tree placed at the item `g` of the same launch grid.

**Stated here:**

* `Expr.Lemmas.eval_inst`, `loads_inst`: an expression whose locals are replaced by expressions computes what
  the original computes on the values of those expressions, and loads what the original and they load;
* `Expr.Lemmas.loads_rename_eq`, `mem_loads_inst`, `mem_loads_subst`: the buffers that occur in a renamed, an
  instantiated and a substituted expression (`Expr.loads`, the syntax);
* `Expr.Lemmas.eval_axisStrideOf`, `eval_gaxisOf`, `loads_axisStrideOf`, `loads_gaxisOf`: the index along an
  axis of an item of a launch whose extents are expressions;
* `SubstAt.Lemmas.agree_atItemOf`: **a tree placed at the item `g` of a launch with the extents `od`** agrees
  with the context at that item of that launch; `SubstAt.Lemmas.posLoads_atItemOf`: its position loads what
  `g` and `od` load;
* `Subst.Lemmas.agree_front`: the substitution into a signature with more parameters and buffers in front
  (`Subst.front`) agrees with the context that has them in front.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {Δ : List Ty}

/-! ### Instantiating the locals -/

/-- **An instantiated expression computes what the original computes**, on locals in which every variable has
the value of the expression it is replaced by. -/
theorem Expr.Lemmas.eval_inst {c : Ctx R S} {Γ Γ' : List Ty} {f : {τ : Ty} → Var Γ τ → Expr S Γ' τ}
    {ρ : Env R Γ} {ρ' : Env R Γ'} (h : ∀ {τ : Ty} (v : Var Γ τ), (f v).eval c ρ' = ρ.get v) {τ : Ty}
    (e : Expr S Γ τ) : (e.inst f).eval c ρ' = e.eval c ρ :=
  Expr.Internal.eval_inst h e

/-- **The loads of an instantiated expression satisfy `P`** when the loads of the original do (on the values of
the expressions of the locals) and the loads of the expressions of the locals do. -/
theorem Expr.Lemmas.loads_inst {c : Ctx R S} {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {Γ Γ' : List Ty}
    {f : {τ : Ty} → Var Γ τ → Expr S Γ' τ} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (h : ∀ {τ : Ty} (v : Var Γ τ), (f v).eval c ρ' = ρ.get v)
    (hf : ∀ {τ : Ty} (v : Var Γ τ), (f v).Loads P c ρ') {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.inst f).Loads P c ρ' :=
  Expr.Internal.loads_inst h hf e

/-! ### The buffers that occur in the syntax -/

/-- The buffers that occur in an expression with renamed locals are those of the original. -/
theorem Expr.Lemmas.loads_rename_eq {Γ Γ' : List Ty} (r : {τ : Ty} → Var Γ τ → Var Γ' τ) {τ : Ty}
    (e : Expr S Γ τ) : (e.rename r).loads = e.loads :=
  Expr.Internal.loads_rename_eq r e

/-- **A buffer that occurs in an instantiated expression** occurs in the original, or in the expression of a
local (`L`: a list that has the buffers of those expressions). -/
theorem Expr.Lemmas.mem_loads_inst {Γ Γ' : List Ty} (f : {τ : Ty} → Var Γ τ → Expr S Γ' τ) (L : List Nat)
    (hf : ∀ {τ : Ty} (v : Var Γ τ), ∀ b ∈ (f v).loads, b ∈ L) {τ : Ty} (e : Expr S Γ τ) :
    ∀ b ∈ (e.inst f).loads, b ∈ e.loads ∨ b ∈ L :=
  Expr.Internal.mem_loads_inst f L hf e

/-- **A buffer that occurs in a substituted expression** is in `L`, when `L` has the renamed buffer of every
buffer of the original and the buffers of the expression of every parameter. -/
theorem Expr.Lemmas.mem_loads_subst (σ : Subst S S' Δ) (L : List Nat)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), ∀ b ∈ (σ.param v).loads, b ∈ L) {Γ : List Ty} {τ : Ty}
    (e : Expr S Γ τ) (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), b.idx ∈ e.loads → (σ.buf b).idx ∈ L) :
    ∀ b ∈ (e.subst σ).loads, b ∈ L :=
  Expr.Internal.mem_loads_subst σ L hparam e hbuf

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

variable {c : Ctx R S} {c' : Ctx R S'} {δ : Env R Δ}

/-- **A tree placed at the item `g` of a launch with the extents `od` agrees with the context at that item**:
when the parameters and the buffers agree along `σ`, `g` computes in `c'` the position of `c`, and `od`
computes the extents of the launch of `c`. The position and the launch of `c'` are free: `c'` is the work item
that evaluates the tree, in a launch of its own. -/
theorem SubstAt.Lemmas.agree_atItemOf {σ : Subst S S' Δ} (g : Expr S' Δ .int) (od : Nat → Expr S' Δ .int)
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
theorem SubstAt.Lemmas.posLoads_atItemOf (σ : Subst S S' Δ) (g : Expr S' Δ .int) (od : Nat → Expr S' Δ .int)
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
  buf b := Subst.Internal.bufs_get_append_inr pb b B c.bufs
  gid := rfl
  odims := rfl

end NumLean.KernelLang
