/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.Internal.Loads
public import NumLean.Kernel.IR.Index

/-!
# A computation depends on its buffers only through its loads

`Ctx.AgreeOn P c c'` (`IR/Internal/Loads.lean`, with the proofs): the contexts `c` and `c'` have the same parameters, position and buffer sizes, and their
buffers hold the same element at every index that satisfies `P`.

* `Expr.Lemmas.eval_congr_of_loads`: when every load of `e` satisfies `P`, `e` evaluates to the same in both;
* `Stmt.Lemmas.eval_congr_of_loads`, `Stmt.Lemmas.writes_congr_of_loads`: a statement whose loads satisfy `P`
  leaves the same locals and issues the same stores in both.

* `Expr.Lemmas.loads_mono`, `Stmt.Lemmas.loads_mono`, `Body.Lemmas.loads_mono`: a weaker condition holds of the
  same loads; `Prim.Lemmas.loads_call`, `Expr.Lemmas.loads_loadN_one`: the loads of a call of a primitive and of
  a load at one index;
* `Expr.Lemmas.loads_of_mem`, `Stmt.Lemmas.loads_of_mem`: a condition that holds of every index of the buffers
  that occur in the syntax (`Expr.loadBufs`, `Stmt.loadBufs`) holds of the loads. So an expression in which a buffer
  does not occur satisfies every condition that is about that buffer only.

So a work item that loads from a buffer only where the buffer has not changed computes what it computes from the
unchanged buffer: the fact under an update in place (`Run/InPlace.lean`).

## The index expressions of `IR/Axes.lean` perform no load

The index expressions of the kernels over `r` axes are built by Lean functions (`IR/Axes.lean`). They perform no
load, whatever the condition `P` on loads; the in-place theorems of the kernels over layouts
(`Lib/Internal/Update/Layout.lean`, `ScatterRed.lean`) use it.

* `Expr.Lemmas.loads_axisSum`, `Expr.Lemmas.loads_layoutPos`: the position of the work item in a layout;
* `Expr.Lemmas.loads_linSum`, `Expr.Lemmas.loads_digitAt`, `Expr.Lemmas.loads_posAt`: the position in a layout of
  the entry at a row-major position `e`, which loads what `e` loads.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **An expression whose loads satisfy `P` evaluates to the same** in two contexts that agree on `P`. -/
theorem Expr.Lemmas.eval_congr_of_loads {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c c' : Ctx R S}
    (h : Ctx.AgreeOn P c c') {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → e.eval c' ρ = e.eval c ρ :=
  Internal.eval_congr_of_loads h ρ e

/-- **A statement whose loads satisfy `P` leaves the same locals and issues the same stores** in two contexts
that agree on `P` (whatever stores were issued before a load). -/
theorem Stmt.Lemmas.congr_of_loads {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop}
    {c c' : Ctx R S} (h : ∀ ws, Ctx.AgreeOn (P ws) c c') {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)), s.Loads P c ρ ws →
      s.eval c' ρ = s.eval c ρ ∧ s.writes c' ρ = s.writes c ρ :=
  Internal.congr_of_loads h s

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

/-! ### Weaker conditions, and the loads of the derived forms -/

/-- The loads of an expression satisfy every condition that follows from one they satisfy. -/
theorem Expr.Lemmas.loads_mono {P Q : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S}
    (h : ∀ {σ : Ty} (b : Var S.bufs σ) (i : Int), P b i → Q b i) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty}
    (e : Expr S Γ τ) : e.Loads P c ρ → e.Loads Q c ρ := by
  induction e with
  | load b i ih => intro hl; exact ⟨ih hl.1, h b _ hl.2⟩
  | loadv b n i ih => intro hl; exact ⟨ih hl.1, fun k => h b _ (hl.2 k)⟩
  | select k a b ihk iha ihb => intro hl; exact ⟨ihk hl.1, iha hl.2.1, ihb hl.2.2⟩
  | vofFn f ih => intro hl j; exact ih j (hl j)
  | call fn xs ih => intro hl j; exact ih j (hl j)
  | var _ | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _
  | litBool _ => intro _; trivial
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih => intro hl; exact ih hl
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb | and a b iha ihb
  | or a b iha ihb | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb =>
    intro hl; exact ⟨iha hl.1, ihb hl.2⟩

/-- The loads of the arguments of a call, by position. -/
theorem EArgs.Lemmas.loads_toFn {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S} {Γ : List Ty} (ρ : Env R Γ) :
    ∀ {args : List Ty} (xs : EArgs S Γ args), (∀ j, (xs.toFn j).Loads P c ρ) ↔ xs.Loads P c ρ
  | [], _ => ⟨fun _ => trivial, fun _ j => j.elim0⟩
  | _ :: _, xs => by
    constructor
    · intro h
      exact ⟨h ⟨0, Nat.succ_pos _⟩,
        (EArgs.Lemmas.loads_toFn ρ xs.2).mp fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩
    · rintro ⟨h1, h2⟩ ⟨j, hj⟩
      cases j with
      | zero => exact h1
      | succ j => exact (EArgs.Lemmas.loads_toFn ρ xs.2).mpr h2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- The loads of a call of a primitive are the loads of its arguments. -/
theorem Prim.Lemmas.loads_call {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S} {Γ : List Ty} (ρ : Env R Γ)
    {args : List Ty} {ret : Ty} (f : Prim args ret) (xs : EArgs S Γ args) :
    (f.call xs).Loads P c ρ ↔ xs.Loads P c ρ :=
  EArgs.Lemmas.loads_toFn ρ xs

/-- The loads of a load at one index. -/
theorem Expr.Lemmas.loads_loadN_one {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S} {Γ : List Ty}
    (ρ : Env R Γ) {τ : Ty} (b : Var S.bufs τ) (i : Expr S Γ .int) :
    (Expr.loadN b [i]).Loads P c ρ ↔ i.Loads P c ρ ∧ P b (i.eval c ρ) := Iff.rfl

/-- The loads of a body satisfy every condition that follows from one they satisfy, when its statements issue
conditions that do not depend on the stores (as `Body.Loads` asks). -/
theorem Stmt.Lemmas.loads_mono {P Q : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S}
    (h : ∀ (ws : List (Write R S.outs)) {σ : Ty} (b : Var S.bufs σ) (i : Int), P ws b i → Q ws b i)
    {Γ : List Ty} (s : Stmt S Γ) : ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)), s.Loads P c ρ ws → s.Loads Q c ρ ws := by
  induction s with
  | skip => intro _ _ _; trivial
  | seq a b iha ihb => intro ρ ws hl; exact ⟨iha ρ ws hl.1, ihb _ _ hl.2⟩
  | assign v e => intro ρ ws hl; exact Expr.Lemmas.loads_mono (h ws) ρ e hl
  | setComp v k e =>
    intro ρ ws hl; exact ⟨Expr.Lemmas.loads_mono (h ws) ρ k hl.1, Expr.Lemmas.loads_mono (h ws) ρ e hl.2⟩
  | letMut e rest ih => intro ρ ws hl; exact ⟨Expr.Lemmas.loads_mono (h ws) ρ e hl.1, ih _ _ hl.2⟩
  | ite k t e iht ihe =>
    intro ρ ws hl
    refine ⟨Expr.Lemmas.loads_mono (h ws) ρ k hl.1, ?_⟩
    have h2 := hl.2
    cases hk : k.eval c ρ with
    | true => rw [hk] at h2; exact iht ρ ws h2
    | false => rw [hk] at h2; exact ihe ρ ws h2
  | forRange lo hi body ih =>
    intro ρ ws hl
    exact ⟨Expr.Lemmas.loads_mono (h ws) ρ lo hl.1, Expr.Lemmas.loads_mono (h ws) ρ hi hl.2.1,
      fun j hj => ih _ _ (hl.2.2 j hj)⟩
  | store b i e =>
    intro ρ ws hl; exact ⟨Expr.Lemmas.loads_mono (h ws) ρ i hl.1, Expr.Lemmas.loads_mono (h ws) ρ e hl.2⟩

/-- The loads of a body satisfy every condition that follows from one they satisfy. -/
theorem Body.Lemmas.loads_mono {P Q : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S}
    (h : ∀ {σ : Ty} (b : Var S.bufs σ) (i : Int), P b i → Q b i) {Γ : List Ty} {τ : Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, b.Loads P c ρ → b.Loads Q c ρ := by
  induction b with
  | ret e => intro ρ hl; exact Expr.Lemmas.loads_mono h ρ e hl
  | letMut e rest ih => intro ρ hl; exact ⟨Expr.Lemmas.loads_mono h ρ e hl.1, ih _ hl.2⟩
  | seq s rest ih =>
    intro ρ hl
    exact ⟨Stmt.Lemmas.loads_mono (fun _ {_} b i hp => h b i hp) s ρ [] hl.1, ih _ hl.2⟩

/-! ### The loads, from the buffers that occur in the syntax -/

/-- **A condition that holds at every index of the buffers that occur in an expression holds of its loads.** -/
theorem Expr.Lemmas.loads_of_mem {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S} {Γ : List Ty}
    (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    (∀ {σ : Ty} (b : Var S.bufs σ) (i : Int), b.idx ∈ e.loadBufs → P b i) → e.Loads P c ρ :=
  Expr.Internal.loads_of_mem ρ e

/-- **A condition that holds at every index of the buffers that occur in a statement holds of its loads**,
whatever stores were issued before. -/
theorem Stmt.Lemmas.loads_of_mem {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S}
    {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)),
      (∀ (ws : List (Write R S.outs)) {σ : Ty} (b : Var S.bufs σ) (i : Int), b.idx ∈ s.loadBufs → P ws b i) →
      s.Loads P c ρ ws :=
  Stmt.Internal.loads_of_mem s

/-! ### The index expressions of `IR/Axes.lean` perform no load -/

section AxesLoads

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

section Loads

variable {S : Sig} {Γ : List Ty}

/-- **`Expr.axisSum` loads what its strides and its accumulator load**: the indices along the axes are no
loads. -/
theorem Expr.Lemmas.loads_axisSum (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ) (r : Nat) :
    ∀ (strs : List (Expr S Γ .int)) (k : Nat) (acc : Expr S Γ .int), (∀ s ∈ strs, s.Loads P c ρ) →
      acc.Loads P c ρ → (Expr.axisSum r strs k acc).Loads P c ρ
  | [], _, _, _, hacc => hacc
  | s :: ss, k, _, hs, hacc =>
    loads_axisSum P c ρ r ss (k + 1) _ (fun t ht => hs t (List.mem_cons_of_mem s ht))
      ⟨hacc, trivial, hs s List.mem_cons_self⟩

/-- **`Expr.layoutPos` performs no load**: the position of the work item in a layout is computed from the
integer parameters and the indices along the axes. -/
theorem Expr.Lemmas.loads_layoutPos (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ)
    (r N B : Nat) (h : B + r < N) (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) :
    (Expr.layoutPos (Γ := Γ) r N B h lift).Loads P c ρ := by
  refine loads_axisSum P c ρ r _ 0 _ (fun s hs => ?_) trivial
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hs
  trivial

/-- **`Expr.linSum` loads what its factors and its accumulator load.** -/
theorem Expr.Lemmas.loads_linSum (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ) :
    ∀ (l : List (Expr S Γ .int × Expr S Γ .int)) (acc : Expr S Γ .int),
      (∀ ab ∈ l, ab.1.Loads P c ρ ∧ ab.2.Loads P c ρ) → acc.Loads P c ρ → (Expr.linSum l acc).Loads P c ρ
  | [], _, _, hacc => hacc
  | (a, b) :: t, _, hl, hacc =>
    loads_linSum P c ρ t _ (fun ab hab => hl ab (List.mem_cons_of_mem _ hab))
      ⟨hacc, (hl (a, b) List.mem_cons_self).1, (hl (a, b) List.mem_cons_self).2⟩

/-- **`Expr.digitAt` loads what the row-major position `e` loads.** -/
theorem Expr.Lemmas.loads_digitAt (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ)
    (r N D : Nat) (hD : D + 2 * r ≤ N) (lift : Var (List.replicate N Ty.int) .int → Var S.params .int)
    (e : Expr S Γ .int) (k : Fin r) (he : e.Loads P c ρ) : (Expr.digitAt r N D hD lift e k).Loads P c ρ := by
  simp only [Expr.digitAt]
  split_ifs <;> first | exact he | exact ⟨he, trivial⟩ | exact ⟨⟨he, trivial⟩, trivial⟩

/-- **`Expr.posAt` loads what the row-major position `e` loads**: the position in a layout of the entry at `e`
is computed from `e` and the integer parameters. -/
theorem Expr.Lemmas.loads_posAt (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ)
    (r N D B : Nat) (hD : D + 2 * r ≤ N) (hB : B + r < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (e : Expr S Γ .int) (he : e.Loads P c ρ) :
    (Expr.posAt r N D B hD hB lift e).Loads P c ρ := by
  refine loads_linSum P c ρ _ _ (fun ab hab => ?_) trivial
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp hab
  exact ⟨loads_digitAt P c ρ r N D hD lift e k he, trivial⟩

end Loads

end AxesLoads

end NumLean.KernelLang
