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

/-- Exact real sum of the leaves. -/
noncomputable def sumLeaves (g : α → ℝ) : SumTree α → ℝ
  | leaf a => g a
  | node l r => sumLeaves g l + sumLeaves g r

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

/-! ## Real sums over trees -/

theorem sumLeaves_add (g h : α → ℝ) (t : SumTree α) :
    t.sumLeaves (fun a => g a + h a) = t.sumLeaves g + t.sumLeaves h := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp only [sumLeaves, ihl, ihr]; ring

theorem sumLeaves_sub (g h : α → ℝ) (t : SumTree α) :
    t.sumLeaves (fun a => g a - h a) = t.sumLeaves g - t.sumLeaves h := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp only [sumLeaves, ihl, ihr]; ring

theorem sumLeaves_mul (c : ℝ) (g : α → ℝ) (t : SumTree α) :
    t.sumLeaves (fun a => c * g a) = c * t.sumLeaves g := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp only [sumLeaves, ihl, ihr]; ring

theorem sumLeaves_const (c : ℝ) (t : SumTree α) : t.sumLeaves (fun _ => c) = t.numLeaves * c := by
  induction t with
  | leaf a => simp [sumLeaves, numLeaves]
  | node l r ihl ihr => simp only [sumLeaves, numLeaves, ihl, ihr]; push_cast; ring

theorem sumLeaves_mono {g h : α → ℝ} {t : SumTree α} (hgh : t.All fun a => g a ≤ h a) :
    t.sumLeaves g ≤ t.sumLeaves h := by
  induction t with
  | leaf a => exact hgh
  | node l r ihl ihr => exact add_le_add (ihl hgh.1) (ihr hgh.2)

theorem sumLeaves_nonneg {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) (t : SumTree α) : 0 ≤ t.sumLeaves g := by
  induction t with
  | leaf a => exact hg a
  | node l r ihl ihr => exact add_nonneg ihl ihr

theorem abs_sumLeaves_le (g : α → ℝ) (t : SumTree α) : |t.sumLeaves g| ≤ t.sumLeaves (fun a => |g a|) := by
  induction t with
  | leaf a => exact le_rfl
  | node l r ihl ihr => exact (abs_add_le _ _).trans (add_le_add ihl ihr)

theorem All.of_forall {p : α → Prop} (h : ∀ a, p a) (t : SumTree α) : t.All p := by
  induction t with
  | leaf a => exact h a
  | node l r ihl ihr => exact ⟨ihl, ihr⟩

theorem All.imp {p q : α → Prop} (h : ∀ a, p a → q a) {t : SumTree α} (ht : t.All p) :
    t.All q := by
  induction t with
  | leaf a => exact h a ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩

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
    (hd : (t.depth : ℝ) * u < 1) :
    |toReal (t.eval f) - t.sumLeaves (fun a => toReal (f a))|
      ≤ gamma u t.depth * t.sumLeaves (fun a => |toReal (f a)|) := by
  have hu := hR.u_nonneg
  induction t with
  | leaf a => simp [eval, sumLeaves, depth]
  | node l r ihl ihr =>
    obtain ⟨hl, hr⟩ := hR.isFinite_add hfin
    set k := max l.depth r.depth
    have hk : ((k + 1 : ℕ) : ℝ) * u < 1 := hd
    have hk' : (k : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (Nat.le_succ k) hk
    have el := ihl hl (natCast_mul_lt_one_of_le hu (le_max_left _ _) hk')
    have er := ihr hr (natCast_mul_lt_one_of_le hu (le_max_right _ _) hk')
    set a := toReal (l.eval f)
    set b := toReal (r.eval f)
    set Sl := l.sumLeaves (fun a => toReal (f a))
    set Sr := r.sumLeaves (fun a => toReal (f a))
    set Al := l.sumLeaves (fun a => |toReal (f a)|)
    set Ar := r.sumLeaves (fun a => |toReal (f a)|)
    have hγ := gamma_nonneg hu hk'
    have hAl : 0 ≤ Al := sumLeaves_nonneg (fun _ => abs_nonneg _) l
    have hAr : 0 ≤ Ar := sumLeaves_nonneg (fun _ => abs_nonneg _) r
    have el' : |a - Sl| ≤ gamma u k * Al :=
      el.trans (mul_le_mul_of_nonneg_right (gamma_mono hu (le_max_left _ _) hk') hAl)
    have er' : |b - Sr| ≤ gamma u k * Ar :=
      er.trans (mul_le_mul_of_nonneg_right (gamma_mono hu (le_max_right _ _) hk') hAr)
    have hSl : |Sl| ≤ Al := abs_sumLeaves_le _ l
    have hSr : |Sr| ≤ Ar := abs_sumLeaves_le _ r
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
          mul_le_mul_of_nonneg_right hstep (add_nonneg hAl hAr)

end SumTree

end NumLean.Rounding
