module

public import NumLean.Kernel.IR.Internal.Loads

/-!
# A computation depends on its buffers only through its loads

`Ctx.AgreeOn P c c'` (`IR/Internal/Loads.lean`, with the proofs): the contexts `c` and `c'` have the same parameters, position and buffer sizes, and their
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

end NumLean.KernelLang
