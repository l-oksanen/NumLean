/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Rounding.SumTree
@[expose] public section

/-!
# Concrete summation orders

* `sequential`: left-to-right (recursive) summation, depth `n - 1`, error `γₙ₋₁`
  (`leaves_sequential`, `eval_sequential`, `depth_sequential`, `all_sequential`).
* `pairwise`: pairwise summation by halving, depth `⌈log₂ n⌉`, error `γ_{⌈log₂ n⌉}`
  (`eval_pairwise`, `depth_pairwise_le`).
-/

namespace NumLean.Rounding

namespace SumTree

variable {α : Type*}

/-! ## Left to right -/

/-- Add the elements of `xs` to `t` one at a time, left to right. -/
def sequential : SumTree α → List α → SumTree α
  | t, [] => t
  | t, a :: as => sequential (node t (leaf a)) as

theorem eval_sequential {R : Type*} [Add R] (f : α → R) (t : SumTree α) (xs : List α) :
    (sequential t xs).eval f = xs.foldl (fun acc a => acc + f a) (t.eval f) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a as ih => simp [sequential, ih, eval]

theorem depth_sequential (t : SumTree α) (xs : List α) :
    (sequential t xs).depth = t.depth + xs.length := by
  induction xs generalizing t with
  | nil => rfl
  | cons a as ih => simp [sequential, ih, depth]; omega

theorem leaves_sequential (t : SumTree α) (xs : List α) :
    (sequential t xs).leaves = t.leaves ++ xs := by
  induction xs generalizing t with
  | nil => simp [sequential]
  | cons a as ih => simp [sequential, ih, leaves]

theorem all_sequential {p : α → Prop} {t : SumTree α} (ht : t.All p) {xs : List α}
    (hxs : ∀ a ∈ xs, p a) : (sequential t xs).All p := by
  induction xs generalizing t with
  | nil => exact ht
  | cons a as ih =>
    exact ih (t := node t (leaf a)) ⟨ht, hxs a (List.mem_cons_self ..)⟩
      (fun b hb => hxs b (List.mem_cons_of_mem _ hb))

/-! ## Pairwise -/

/-- Pairwise summation of `f lo, f (lo+1), …, f (lo+n)` (that is `n + 1` terms): split in two
halves, sum each recursively, add. -/
def pairwise (f : ℕ → α) (lo : ℕ) : ℕ → SumTree α
  | 0 => leaf (f lo)
  | n + 1 =>
    node (pairwise f lo ((n + 2) / 2 - 1)) (pairwise f (lo + (n + 2) / 2) (n + 1 - (n + 2) / 2))
termination_by n => n
decreasing_by all_goals omega

theorem depth_pairwise_le (f : ℕ → α) (lo n k : ℕ) (h : n + 1 ≤ 2 ^ k) :
    (pairwise f lo n).depth ≤ k := by
  induction k generalizing lo n with
  | zero =>
    have : n = 0 := by simpa using h
    subst this; simp [pairwise, depth]
  | succ k ih =>
    match n with
    | 0 => simp [pairwise, depth]
    | n + 1 =>
      rw [pairwise, depth]
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hl := ih lo ((n + 2) / 2 - 1) (by omega)
      have hr := ih (lo + (n + 2) / 2) (n + 1 - (n + 2) / 2) (by omega)
      omega

theorem eval_pairwise {M : Type*} [AddCommMonoid M] (g : α → M) (f : ℕ → α) (lo n : ℕ) :
    (pairwise f lo n).eval g = ∑ i ∈ Finset.range (n + 1), g (f (lo + i)) := by
  induction n using Nat.strong_induction_on generalizing lo with
  | _ n ih =>
    match n with
    | 0 => simp [pairwise, eval]
    | n + 1 =>
      rw [pairwise, eval, ih _ (by omega), ih _ (by omega)]
      generalize hm : (n + 2) / 2 = m
      have hm1 : 1 ≤ m := by omega
      have e : n + 1 + 1 = m + (n + 1 - m + 1) := by omega
      have e2 : m - 1 + 1 = m := by omega
      rw [e2]
      conv_rhs => rw [e, Finset.sum_range_add]
      simp only [add_assoc]

/-! ## Error bounds -/


variable {R : Type*} [Add R] [Sub R] [Mul R] [Div R] [Zero R]
  {toReal : R → ℝ} {IsFinite : R → Prop} {u η : ℝ}

/-- **Recursive summation** `((x₀ + x₁) + x₂) + …`: error `γₙ (|x₀| + Σ |xᵢ|)`, `n = xs.length`. -/
theorem foldl_add_error_le (hR : IsRoundingModel toReal IsFinite u η) (x₀ : R) (xs : List R)
    (hfin : IsFinite (xs.foldl (· + ·) x₀))
    (hn : GammaValid u xs.length) :
    |toReal (xs.foldl (· + ·) x₀) - (toReal x₀ + (xs.map toReal).sum)|
      ≤ gamma u xs.length * (|toReal x₀| + (xs.map fun x => |toReal x|).sum) := by
  have e := eval_sequential id (leaf x₀) xs
  simp only [eval, id] at e
  have ht := eval_error_le hR (f := id) (sequential (leaf x₀) xs)
  simp only [id, e, depth_sequential, depth, zero_add, eval_eq_sum_leaves, leaves_sequential, leaves,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at ht
  exact ht hfin hn

/-- **Pairwise summation** of `x lo, …, x (lo + n)` with `n + 1 ≤ 2 ^ k`: error `γₖ Σ |xᵢ|`. -/
theorem pairwise_error_le (hR : IsRoundingModel toReal IsFinite u η) (x : ℕ → R)
    (lo n k : ℕ) (hk : n + 1 ≤ 2 ^ k)
    (hfin : IsFinite ((pairwise x lo n).eval id)) (hu : GammaValid u k) :
    |toReal ((pairwise x lo n).eval id) - ∑ i ∈ Finset.range (n + 1), toReal (x (lo + i))|
      ≤ gamma u k * ∑ i ∈ Finset.range (n + 1), |toReal (x (lo + i))| := by
  have hd := depth_pairwise_le x lo n k hk
  have h0 := hR.u_nonneg
  have ht := eval_error_le hR (f := id) (pairwise x lo n) hfin (GammaValid.mono h0 hd hu)
  simp only [id, eval_pairwise] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right (gamma_mono h0 hd hu) ?_)
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

end SumTree

end NumLean.Rounding
