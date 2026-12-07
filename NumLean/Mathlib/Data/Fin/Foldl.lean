/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity

/-!
# `Fin.foldl` loops as sums

The value of an additive loop over `Fin n`, in `AddCommMonoid` and, for the alternating sum, in
`CommRing`. They do not apply at floats, which have no such instance. Also the loops of a `Bool` test
(`foldl_eq_true_iff`) and of any test that each step keeps (`foldl_pred_iff`), of a single overwriting step (`foldl_ite_eq`) and of a list-appending step
(`foldl_append_of_step`), the induction over the steps (`foldl_induction`), and `foldl_cond_start`: the
conditional adds from `a` are `a` plus those from `0`, for an associative `+` with right unit `0` (no
`AddCommMonoid`, so it applies to floats' models too).

The slot lemma `obs_foldl_eq_foldl` (if every step of a `Fin.foldl` changes one slot, the observation of the
slot `q` after the fold is the fold of the conditional updates of the slot) and the folds of the conditional
updates at a slot that an index table hits once or never: `foldl_write_of_eq`, `foldl_write_of_forall_ne`,
`foldl_update_of_eq` and `foldl_update_of_forall_ne`. `foldl_ite_eq` is the write lemma at `idx = Fin.val`.
-/

public section

namespace Fin

variable {R : Type*}

/-- A `Fin.foldl` loop that adds `h t` from `a` is `a` plus the sum of the `h t`. -/
theorem foldl_add_eq_add_sum [AddCommMonoid R] (m : Nat) (a : R) (h : Fin m → R) :
    Fin.foldl m (fun acc t => acc + h t) a = a + ∑ t, h t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.foldl_succ_last, ih, Fin.sum_univ_castSucc, add_assoc]

/-- A `Fin.foldl` loop that adds `f i` from `0` is the sum of the `f i`. -/
theorem foldl_add_eq_sum [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    Fin.foldl n (fun acc i => acc + f i) 0 = ∑ i, f i := by
  rw [foldl_add_eq_add_sum, zero_add]

/-- A `Fin.foldl` of a step `g` from `a` is `true` iff `a` is and every step passes, when a step keeps the
accumulator `true` iff its own test `Q o` holds. -/
theorem foldl_eq_true_iff {n : Nat} (g : Bool → Fin n → Bool) (Q : Fin n → Prop)
    (hg : ∀ (a : Bool) (o : Fin n), g a o = true ↔ a = true ∧ Q o) (a : Bool) :
    Fin.foldl n g a = true ↔ a = true ∧ ∀ o, Q o := by
  induction n generalizing a with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, ih (fun x i => g x i.succ) (fun i => Q i.succ) (fun a o => hg a o.succ),
      hg, Fin.forall_fin_succ]
    tauto

/-- A `Fin.foldl` of a step `g` from `a` satisfies `P` iff `a` does and every step passes, when a step keeps `P` of
the accumulator iff `P` held before and its own test `Q o` holds. `foldl_eq_true_iff` is the case `P a := a = true`;
an upper bound `· ≤ c` of a fold of `max` is another. -/
theorem foldl_pred_iff {α : Sort*} {n : Nat} (g : α → Fin n → α) (P : α → Prop) (Q : Fin n → Prop)
    (hg : ∀ (a : α) (o : Fin n), P (g a o) ↔ P a ∧ Q o) (a : α) :
    P (Fin.foldl n g a) ↔ P a ∧ ∀ o, Q o := by
  induction n generalizing a with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, ih (fun x i => g x i.succ) (fun i => Q i.succ) (fun a o => hg a o.succ),
      hg, Fin.forall_fin_succ]
    tauto

/-! ### The observation of one slot, and writes at a slot -/

section Slot

variable {σ α P : Type _} [DecidableEq P]

/-- **The slot lemma.** If the step `k` changes the observation of the slot `q` by `g k` when it writes to
`q` (`idx k = q`) and leaves it alone otherwise, the observation of the slot `q` after the `Fin.foldl` of
the steps is the `Fin.foldl` of the conditional updates, from the observation of the start state. -/
theorem obs_foldl_eq_foldl {n : Nat} (step : Fin n → σ → σ) (obs : σ → α) (idx : Fin n → P)
    (g : Fin n → α → α) (q : P)
    (hstep : ∀ (k : Fin n) (s : σ), obs (step k s) = if idx k = q then g k (obs s) else obs s)
    (s : σ) :
    obs (Fin.foldl n (fun s k => step k s) s) =
      Fin.foldl n (fun acc k => if idx k = q then g k acc else acc) (obs s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, hstep,
      ih (fun k => step k.castSucc) (fun k => idx k.castSucc) (fun k => g k.castSucc)
        (fun k s => hstep k.castSucc s)]

end Slot

section Writes

variable {α : Type _} {P : Type _} [DecidableEq P] {n : Nat}

private theorem foldl_write_list_of_forall_ne (idx : Fin n → P) (w : Fin n → α) (p : P)
    (l : List (Fin n)) (x : α) (hne : ∀ k ∈ l, idx k ≠ p) :
    l.foldl (fun acc j => if idx j = p then w j else acc) x = x := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, hne a List.mem_cons_self, ite_false]
    exact ih x fun k hk => hne k (List.mem_cons_of_mem a hk)

/-- A write at the position `p`: when the table hits `p` at the entry `k` and nowhere else, the fold of
the writes `g k _ = w k` is `w k`. -/
theorem foldl_write_of_eq (idx : Fin n → P) (w : Fin n → α) (p : P) (x : α) (k : Fin n)
    (hinj : Function.Injective idx) (hk : idx k = p) :
    Fin.foldl n (fun acc j => if idx j = p then w j else acc) x = w k := by
  have key : ∀ (l : List (Fin n)) (x : α), k ∈ l →
      l.foldl (fun acc j => if idx j = p then w j else acc) x = w k := by
    intro l
    induction l with
    | nil => intro x h; simp at h
    | cons a t ih =>
      intro x h
      by_cases hkt : k ∈ t
      · simpa only [List.foldl_cons] using ih _ hkt
      · have hka : a = k := by
          rcases List.mem_cons.1 h with h | h
          · exact h.symm
          · exact absurd h hkt
        subst hka
        simp only [List.foldl_cons, hk, ite_true]
        exact foldl_write_list_of_forall_ne idx w p t _ fun j hj hjp =>
          hkt (hinj (hjp.trans hk.symm) ▸ hj)
  rw [Fin.foldl_eq_finRange_foldl]
  exact key _ x (List.mem_finRange k)

/-- A position that the table never hits keeps its start value. -/
theorem foldl_write_of_forall_ne (idx : Fin n → P) (w : Fin n → α) (p : P) (x : α)
    (hne : ∀ k : Fin n, idx k ≠ p) :
    Fin.foldl n (fun acc j => if idx j = p then w j else acc) x = x := by
  rw [Fin.foldl_eq_finRange_foldl]
  exact foldl_write_list_of_forall_ne idx w p _ x fun k _ => hne k

/-- A position that the table never hits keeps its start value, for any update `g`. -/
theorem foldl_update_of_forall_ne (idx : Fin n → P) (g : Fin n → α → α) (p : P) (x : α)
    (hne : ∀ k : Fin n, idx k ≠ p) :
    Fin.foldl n (fun acc j => if idx j = p then g j acc else acc) x = x := by
  have key : ∀ (l : List (Fin n)) (x : α),
      l.foldl (fun acc j => if idx j = p then g j acc else acc) x = x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons a t ih => intro x; simp only [List.foldl_cons, hne a, ite_false]; exact ih x
  rw [Fin.foldl_eq_finRange_foldl]
  exact key _ x

/-- An update at the position `p`: when the table hits `p` at the entry `k` and nowhere else, the fold of the
conditional updates `g` is `g k` applied to the start value. -/
theorem foldl_update_of_eq (idx : Fin n → P) (g : Fin n → α → α) (p : P) (x : α) (k : Fin n)
    (hinj : Function.Injective idx) (hk : idx k = p) :
    Fin.foldl n (fun acc j => if idx j = p then g j acc else acc) x = g k x := by
  have none : ∀ (l : List (Fin n)) (x : α), k ∉ l →
      l.foldl (fun acc j => if idx j = p then g j acc else acc) x = x := by
    intro l
    induction l with
    | nil => intro x _; rfl
    | cons a t ih =>
      intro x h
      have hne : idx a ≠ p := fun h' => h (List.mem_cons.2 (Or.inl (hinj (h'.trans hk.symm)).symm))
      simp only [List.foldl_cons, hne, ite_false]
      exact ih x fun h' => h (List.mem_cons_of_mem a h')
  have key : ∀ (l : List (Fin n)) (x : α), l.Nodup → k ∈ l →
      l.foldl (fun acc j => if idx j = p then g j acc else acc) x = g k x := by
    intro l
    induction l with
    | nil => intro x _ h; simp at h
    | cons a t ih =>
      intro x hnd h
      by_cases hkt : k ∈ t
      · have hak : a ≠ k := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hkt)
        have hne : idx a ≠ p := fun h' => hak (hinj (h'.trans hk.symm))
        simp only [List.foldl_cons, hne, ite_false]
        exact ih x (List.nodup_cons.1 hnd).2 hkt
      · have hka : a = k := by
          rcases List.mem_cons.1 h with h | h
          · exact h.symm
          · exact absurd h hkt
        subst hka
        simp only [List.foldl_cons, hk, ite_true]
        exact none t _ hkt
  rw [Fin.foldl_eq_finRange_foldl]
  exact key _ x (List.nodup_finRange n) (List.mem_finRange k)

end Writes

/-- The fold of the conditional adds of `w` started at `a` is `a` plus the fold started at `0`, for an
associative `+` with right unit `0`. -/
theorem foldl_cond_start {X : Type*} [Add X] [Zero X] {n : Nat} (p : Fin n → Prop) [DecidablePred p]
    (w : Fin n → X) (assoc : ∀ a b d : X, a + b + d = a + (b + d)) (add_zero : ∀ a : X, a + 0 = a)
    (a : X) :
    Fin.foldl n (fun acc k => if p k then acc + w k else acc) a =
      a + Fin.foldl n (fun acc k => if p k then acc + w k else acc) 0 := by
  induction n generalizing a with
  | zero => exact (add_zero a).symm
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
      ih (fun k => p k.castSucc) (fun k => w k.castSucc) a]
    split_ifs
    · exact assoc ..
    · rfl

/-- The fold that overwrites its state at the step `q` only, with `g q`, ends with `g q`. -/
theorem foldl_ite_eq {α : Type _} {n : Nat} (g : Fin n → α) (q : Nat) (hq : q < n) (a : α) :
    Fin.foldl n (fun acc t => if t.1 = q then g t else acc) a = g ⟨q, hq⟩ :=
  foldl_write_of_eq (fun t => t.1) g q a ⟨q, hq⟩ Fin.val_injective rfl

/-- **Induction over a fold.** A property `motive i s` of the state `s` after `i` steps, which the start has
(`h0`) and every step keeps (`hf`), holds after the `n` steps. The `Fin.foldl` analogue of core's
`Array.foldl_induction`. -/
theorem foldl_induction {σ : Type _} {n : Nat} (motive : Nat → σ → Prop) (f : σ → Fin n → σ) (init : σ)
    (h0 : motive 0 init) (hf : ∀ (t : Fin n) (s : σ), motive t.1 s → motive (t.1 + 1) (f s t)) :
    motive n (Fin.foldl n f init) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    exact hf (Fin.last n) _ (ih (fun s t => f s t.castSucc) (fun t s h => hf t.castSucc s h))

/-- **A fold that appends a list per step.** If every step `F t` takes a state of the list `l` to a state of
`l ++ L t` while the length stays at most `B`, the fold of the steps takes a state of `l` to a state of
`l ++ (finRange n).flatMap L`. -/
theorem foldl_append_of_step {σ α : Type _} {n : Nat} (F : Fin n → σ → σ) (L : Fin n → List α)
    (P : σ → List α → Prop) (B : Nat)
    (hF : ∀ (t : Fin n) (s : σ) (l : List α), (l ++ L t).length ≤ B → P s l → P (F t s) (l ++ L t))
    (s : σ) (l : List α) (h : P s l) (hB : (l ++ (List.finRange n).flatMap L).length ≤ B) :
    P (Fin.foldl n (fun s t => F t s) s) (l ++ (List.finRange n).flatMap L) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Fin.foldl_succ_last, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
      List.flatMap_singleton, ← List.append_assoc]
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton,
      ← List.append_assoc] at hB
    refine hF (Fin.last n) _ _ hB ?_
    exact ih (fun t => F t.castSucc) (fun t => L t.castSucc) (fun t s l => hF t.castSucc s l)
      (by simp only [List.length_append] at hB ⊢; omega)

/-- A `Fin.foldl` loop from `0` that adds the terms of even index and subtracts the others is the
alternating sum. -/
theorem foldl_alt_eq_sum [CommRing R] (n : Nat) (f : Fin n → R) :
    Fin.foldl n (fun acc i => if i.val % 2 == 0 then acc + f i else acc - f i) 0 =
      ∑ i : Fin n, (-1) ^ (i : ℕ) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at *
    rw [ih (fun i => f i.castSucc)]
    rcases Nat.even_or_odd n with h | h
    · simp [Nat.even_iff.mp h, h.neg_one_pow]
    · simp [Nat.odd_iff.mp h, h.neg_one_pow, sub_eq_add_neg]

end Fin
