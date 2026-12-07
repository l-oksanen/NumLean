/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.Locals
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Frame lemmas: a statement changes only the locals it assigns

The `int` value at a position (`Env.intAt`, `Machine/Locals.lean`) under the operations on environments, and the
frame lemma of the two analyses of `Machine/`: the `int` value at a position that a statement does not assign
(`Stmt.assigned`) is the same after it (`Stmt.Lemmas.intAt_eval`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Env

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The `int` at a later position of an environment is the one of its tail. -/
theorem Env.Lemmas.intAt_succ {σ : Ty} {Γ : List Ty} (ρ : Env R (σ :: Γ)) (j : Nat) :
    ρ.intAt (j + 1) = Env.intAt ρ.2 j := by
  cases σ <;> rfl

/-- The `int` at the position of an `int` variable is its value. -/
theorem Env.Lemmas.intAt_idx : {Γ : List Ty} → (x : Var Γ .int) → (ρ : Env R Γ) → ρ.intAt x.idx = ρ.get x
  | _, .here, _ => rfl
  | σ :: _, .there x, ρ => by
    have := Env.Lemmas.intAt_idx x ρ.2
    cases σ <;> exact this

/-- A component of a small array changes no `int` value. -/
theorem Env.Lemmas.intAt_set_arr : {Γ : List Ty} → {r : Rank} → {sh : Shape r} → (x : Var Γ (.arr sh)) →
    (y : SmallTensor R sh) → (ρ : Env R Γ) → (j : Nat) → (ρ.set x y).intAt j = ρ.intAt j
  | _ :: _, _, _, .here, _, _, j => by cases j <;> rfl
  | σ :: _, _, _, .there x, y, ρ, j => by
    cases j with
    | zero => cases σ <;> rfl
    | succ j =>
      have := Env.Lemmas.intAt_set_arr x y ρ.2 j
      cases σ <;> exact this

/-- An assignment changes the `int` value at the position of its variable only. -/
theorem Env.Lemmas.intAt_set : {Γ : List Ty} → {τ : Ty} → (x : Var Γ τ) → (y : τ.denote R) → (ρ : Env R Γ) →
    (j : Nat) → j ≠ x.idx → (ρ.set x y).intAt j = ρ.intAt j
  | σ :: _, _, .here, _, _, j, h => by
    cases j with
    | zero => exact absurd rfl h
    | succ j => cases σ <;> rfl
  | σ :: _, _, .there x, y, ρ, j, h => by
    cases j with
    | zero => cases σ <;> rfl
    | succ j =>
      have := Env.Lemmas.intAt_set x y ρ.2 j (by simpa [Var.idx] using h)
      cases σ <;> exact this

/-- An assignment to an `int` variable sets the `int` value at its position. -/
theorem Env.Lemmas.intAt_set_self : {Γ : List Ty} → (x : Var Γ .int) → (y : Int) → (ρ : Env R Γ) →
    (ρ.set x y).intAt x.idx = y
  | _ :: _, .here, _, _ => rfl
  | σ :: _, .there x, y, ρ => by
    have := Env.Lemmas.intAt_set_self x y ρ.2
    cases σ <;> exact this

end Env

/-! ### A statement changes only the locals it assigns -/

section Frame

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- A position that the tail of a statement under one more local does not assign. -/
theorem Stmt.Lemmas.succ_not_mem_assigned {l : List Nat} {j : Nat}
    (h : j ∉ l.filterMap fun j => if j = 0 then none else some (j - 1)) : j + 1 ∉ l := fun hm =>
  h (List.mem_filterMap.mpr ⟨j + 1, hm, by simp⟩)

/-- **A statement changes only the locals it assigns**: the `int` value at a position that is not one of
`Stmt.assigned` is the same after the statement. -/
theorem Stmt.Lemmas.intAt_eval (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (j : Nat), j ∉ s.assigned → (s.eval c ρ).intAt j = ρ.intAt j := by
  induction s with
  | skip => intro ρ j _; rfl
  | seq a b iha ihb =>
    intro ρ j h
    simp only [Stmt.assigned, List.mem_append, not_or] at h
    show (b.eval c (a.eval c ρ)).intAt j = _
    rw [ihb _ j h.2, iha ρ j h.1]
  | assign v e =>
    intro ρ j h
    simp only [Stmt.assigned, List.mem_singleton] at h
    exact Env.Lemmas.intAt_set v _ ρ j h
  | setComp v k e =>
    intro ρ j h
    simp only [Stmt.assigned, List.mem_singleton] at h
    exact Env.Lemmas.intAt_set v _ ρ j h
  | letMut e rest ih =>
    intro ρ j h
    have := ih (e.eval c ρ, ρ) (j + 1) (Stmt.Lemmas.succ_not_mem_assigned h)
    rw [Env.Lemmas.intAt_succ, Env.Lemmas.intAt_succ] at this
    exact this
  | ite k t e iht ihe =>
    intro ρ j h
    simp only [Stmt.assigned, List.mem_append, not_or] at h
    show (bif k.eval c ρ then t.eval c ρ else e.eval c ρ).intAt j = _
    cases k.eval c ρ
    · exact ihe ρ j h.2
    · exact iht ρ j h.1
  | forRange lo hi body ih =>
    intro ρ j h
    have h' := Stmt.Lemmas.succ_not_mem_assigned h
    show (forLoop (lo.eval c ρ) (hi.eval c ρ - lo.eval c ρ).toNat (fun i ρ => (body.eval c (i, ρ)).2) ρ).intAt j = _
    generalize (hi.eval c ρ - lo.eval c ρ).toNat = n
    induction n with
    | zero => rfl
    | succ n ihn =>
      rw [KernelLang.Lemmas.forLoop_succ]
      have := ih ((lo.eval c ρ + (n : Int) : Int), forLoop (lo.eval c ρ) n (fun i ρ => (body.eval c (i, ρ)).2) ρ)
        (j + 1) h'
      rw [Env.Lemmas.intAt_succ, Env.Lemmas.intAt_succ] at this
      rw [this, ihn]
  | store b i e => intro ρ j _; rfl

/-- The body of a statement under one more local changes only the outer locals it assigns. -/
theorem Stmt.Lemmas.intAt_eval_tail (c : Ctx R S) {Γ : List Ty} {σ : Ty} (s : Stmt S (σ :: Γ))
    (ρ : Env R (σ :: Γ)) (j : Nat) (h : j ∉ s.assigned.filterMap fun j => if j = 0 then none else some (j - 1)) :
    Env.intAt (s.eval c ρ).2 j = Env.intAt ρ.2 j := by
  have := Stmt.Lemmas.intAt_eval c s ρ (j + 1) (Stmt.Lemmas.succ_not_mem_assigned h)
  rw [Env.Lemmas.intAt_succ, Env.Lemmas.intAt_succ] at this
  exact this

end Frame

end NumLean.KernelLang
