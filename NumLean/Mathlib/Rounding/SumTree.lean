module

public import NumLean.Mathlib.Rounding.Model
public import NumLean.Mathlib.Rounding.Gamma
@[expose] public section

/-!
# Summation in an arbitrary order

A `SumTree α` is a binary tree with leaves in `α`; `t.eval f` adds the values `f a` of the leaves
in the order given by the tree. Every way of summing a list in floating point (left to right,
pairwise, blocked, reordered, in parallel) is `eval` of some tree, so error bounds proved here
hold whatever order a kernel or compiler chooses. The bound depends only on the depth.

The exact sum of the leaves is `t.eval g` at `ℝ` (or any additive commutative monoid); it is the
list sum over the leaves (`eval_eq_sum_leaves`), with `abs_eval_le` and `eval_abs_nonneg`.

Main result (Higham, (4.4)):
`|fl(Σ xᵢ) - Σ xᵢ| ≤ γ_d Σ |xᵢ|` where `d` is the depth of the tree.
-/

namespace NumLean.Rounding

/-- A binary summation tree. -/
inductive SumTree (α : Type*) where
  | leaf (a : α)
  | node (l r : SumTree α)

namespace SumTree

variable {α : Type*}

/-- Sum the leaves in the order given by the tree. -/
def eval {R : Type*} [Add R] (f : α → R) : SumTree α → R
  | leaf a => f a
  | node l r => eval f l + eval f r

/-- Number of additions on the longest root-to-leaf path. -/
def depth : SumTree α → ℕ
  | leaf _ => 0
  | node l r => max l.depth r.depth + 1

/-- Number of leaves. -/
def numLeaves : SumTree α → ℕ
  | leaf _ => 1
  | node l r => l.numLeaves + r.numLeaves

/-- `p` holds at every leaf. -/
def All (p : α → Prop) : SumTree α → Prop
  | leaf a => p a
  | node l r => l.All p ∧ r.All p

/-- The leaves, left to right. -/
def leaves : SumTree α → List α
  | leaf a => [a]
  | node l r => l.leaves ++ r.leaves

/-! ## Exact sums over trees -/

/-- The sum over a tree in an additive commutative monoid (the exact sum at `ℝ`) is the list sum
over its leaves, so Mathlib's list lemmas (`List.sum_map_add`, `List.le_sum_of_subadditive`, …)
apply. -/
theorem eval_eq_sum_leaves {M : Type*} [AddCommMonoid M] (g : α → M) (t : SumTree α) :
    t.eval g = (t.leaves.map g).sum := by
  induction t with
  | leaf a => simp [eval, leaves]
  | node l r ihl ihr => simp [eval, leaves, ihl, ihr]

theorem numLeaves_eq (t : SumTree α) : t.numLeaves = t.leaves.length := by
  induction t with
  | leaf a => simp [numLeaves, leaves]
  | node l r ihl ihr => simp [numLeaves, leaves, ihl, ihr]

/-- `p` holds at every leaf iff it holds for every element of `leaves`. -/
theorem all_iff_forall_mem_leaves {p : α → Prop} (t : SumTree α) :
    t.All p ↔ ∀ a ∈ t.leaves, p a := by
  induction t with
  | leaf a => simp [All, leaves]
  | node l r ihl ihr => simp [All, leaves, ihl, ihr, or_imp, forall_and]

/-- The triangle inequality for the exact sum over a tree. -/
theorem abs_eval_le (g : α → ℝ) (t : SumTree α) :
    |t.eval g| ≤ t.eval (fun a => |g a|) := by
  simpa [eval_eq_sum_leaves, List.map_map, Function.comp_def] using
    List.le_sum_of_subadditive (abs : ℝ → ℝ) abs_zero.le abs_add_le (t.leaves.map g)

theorem eval_abs_nonneg (g : α → ℝ) (t : SumTree α) : 0 ≤ t.eval (fun a => |g a|) := by
  rw [eval_eq_sum_leaves]
  exact List.sum_nonneg (by simp)

/-! ## Floating-point summation -/


variable {R : Type*} [Add R] [Sub R] [Mul R] [Div R] [Zero R]
  {toReal : R → ℝ} {IsFinite : R → Prop} {u η : ℝ}

/-- If a sum is finite, so is every summand. -/
theorem all_isFinite (hR : IsRoundingModel toReal IsFinite u η) {f : α → R} {t : SumTree α} (h : IsFinite (t.eval f)) :
    t.All fun a => IsFinite (f a) := by
  induction t with
  | leaf a => exact h
  | node l r ihl ihr =>
    obtain ⟨hl, hr⟩ := hR.isFinite_add h
    exact ⟨ihl hl, ihr hr⟩

/-- **Summation error in any order.** If the computed sum is finite, its error is at most
`γ_d Σ |xᵢ|`, `d` the depth of the summation tree. -/
theorem eval_error_le (hR : IsRoundingModel toReal IsFinite u η)
    {f : α → R} (t : SumTree α) (hfin : IsFinite (t.eval f))
    (hd : GammaValid u t.depth) :
    |toReal (t.eval f) - t.eval (fun a => toReal (f a))|
      ≤ gamma u t.depth * t.eval (fun a => |toReal (f a)|) := by
  have hu := hR.u_nonneg
  induction t with
  | leaf a => simp [eval, depth]
  | node l r ihl ihr =>
    obtain ⟨hl, hr⟩ := hR.isFinite_add hfin
    set k := max l.depth r.depth
    have hk : GammaValid u (k + 1) := hd
    have hk' : GammaValid u k := GammaValid.mono hu (Nat.le_succ k) hk
    have el := ihl hl (GammaValid.mono hu (le_max_left _ _) hk')
    have er := ihr hr (GammaValid.mono hu (le_max_right _ _) hk')
    set a := toReal (l.eval f)
    set b := toReal (r.eval f)
    set Sl := l.eval (fun a => toReal (f a))
    set Sr := r.eval (fun a => toReal (f a))
    set Al := l.eval (fun a => |toReal (f a)|)
    set Ar := r.eval (fun a => |toReal (f a)|)
    have hγ := gamma_nonneg hu hk'
    have hAl : 0 ≤ Al := eval_abs_nonneg _ l
    have hAr : 0 ≤ Ar := eval_abs_nonneg _ r
    have el' : |a - Sl| ≤ gamma u k * Al :=
      el.trans (mul_le_mul_of_nonneg_right (gamma_mono hu (le_max_left _ _) hk') hAl)
    have er' : |b - Sr| ≤ gamma u k * Ar :=
      er.trans (mul_le_mul_of_nonneg_right (gamma_mono hu (le_max_right _ _) hk') hAr)
    have hSl : |Sl| ≤ Al := abs_eval_le _ l
    have hSr : |Sr| ≤ Ar := abs_eval_le _ r
    have hadd : |toReal (l.eval f + r.eval f) - (a + b)| ≤ u * |a + b| := hR.add_error_le hfin
    have hab : |a + b| ≤ (1 + gamma u k) * (Al + Ar) := by
      have := abs_add_le (a - Sl + (b - Sr)) (Sl + Sr)
      have h2 := abs_add_le (a - Sl) (b - Sr)
      have h3 := abs_add_le Sl Sr
      rw [show a - Sl + (b - Sr) + (Sl + Sr) = a + b by ring] at this
      nlinarith
    have hstep := gamma_succ hu hk
    show |toReal (l.eval f + r.eval f) - (Sl + Sr)| ≤ gamma u (k + 1) * (Al + Ar)
    calc |toReal (l.eval f + r.eval f) - (Sl + Sr)|
        ≤ |toReal (l.eval f + r.eval f) - (a + b)| + |a - Sl| + |b - Sr| := by
          have := abs_add_le (toReal (l.eval f + r.eval f) - (a + b)) ((a - Sl) + (b - Sr))
          have h2 := abs_add_le (a - Sl) (b - Sr)
          rw [show toReal (l.eval f + r.eval f) - (a + b) + (a - Sl + (b - Sr))
            = toReal (l.eval f + r.eval f) - (Sl + Sr) by ring] at this
          linarith
      _ ≤ u * ((1 + gamma u k) * (Al + Ar)) + gamma u k * Al + gamma u k * Ar := by
          gcongr
          exact hadd.trans (mul_le_mul_of_nonneg_left hab hu)
      _ = (gamma u k + u + u * gamma u k) * (Al + Ar) := by ring
      _ ≤ gamma u (k + 1) * (Al + Ar) :=
          mul_le_mul_of_nonneg_right (by linarith [hstep]) (add_nonneg hAl hAr)

/-- **Summing approximate terms in any order.** Leaves are computed values `f a` approximating
`g a` within `ε a`. -/
theorem eval_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    {f : α → R} (g ε : α → ℝ) (t : SumTree α)
    (hleaf : t.All fun a => IsFinite (f a) → |toReal (f a) - g a| ≤ ε a)
    (hfin : IsFinite (t.eval f)) (hd : GammaValid u t.depth) :
    |toReal (t.eval f) - t.eval g|
      ≤ gamma u t.depth * t.eval (fun a => |g a| + ε a) + t.eval ε := by
  have hu := hR.u_nonneg
  have hγ := gamma_nonneg hu hd
  have hleaf' : ∀ a ∈ t.leaves, |toReal (f a) - g a| ≤ ε a := fun a ha =>
    (all_iff_forall_mem_leaves t).1 hleaf a ha ((all_iff_forall_mem_leaves t).1 (all_isFinite hR hfin) a ha)
  have hsum := eval_error_le hR t hfin hd
  have hdiff : |t.eval (fun a => toReal (f a)) - t.eval g| ≤ t.eval ε := by
    have hsub : t.eval (fun a => toReal (f a)) - t.eval g
        = t.eval (fun a => toReal (f a) - g a) := by
      simp only [eval_eq_sum_leaves]
      induction t.leaves with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hsub]
    refine (abs_eval_le _ t).trans ?_
    rw [eval_eq_sum_leaves, eval_eq_sum_leaves]
    exact List.sum_le_sum hleaf'
  have habs : t.eval (fun a => |toReal (f a)|) ≤ t.eval (fun a => |g a| + ε a) := by
    rw [eval_eq_sum_leaves, eval_eq_sum_leaves]
    refine List.sum_le_sum fun a ha => ?_
    have := abs_sub_abs_le_abs_sub (toReal (f a)) (g a)
    linarith [hleaf' a ha]
  calc |toReal (t.eval f) - t.eval g|
      ≤ |toReal (t.eval f) - t.eval (fun a => toReal (f a))|
          + |t.eval (fun a => toReal (f a)) - t.eval g| := abs_sub_le _ _ _
    _ ≤ gamma u t.depth * t.eval (fun a => |g a| + ε a) + t.eval ε := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left habs hγ)

end SumTree

end NumLean.Rounding
