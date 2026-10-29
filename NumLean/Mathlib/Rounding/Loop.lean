module

public import NumLean.Mathlib.Rounding.Approx
@[expose] public section

/-!
# Left-to-right loop sums from `0`

The accumulation loop `let mut acc := 0; for a in l do acc := acc + h a` of the reference kernel
bodies is `l.foldl (fun acc a => acc + h a) 0`. Its first addition `0 + h a₀` is exact (the
field `toReal_zero_add` of the rounding model, `0 + a`), so the loop is a summation tree of depth
`l.length - 1` and the bounds of `Approx` and `SumOrders` apply. This is a port of the prototype
`LeanRounding/BLAS.lean` (`loopSum_err`, `sum_err`, `dot_err`) and `Complex.lean` (`loop_two_err`)
from `Fin n` to an arbitrary list `l`. The `Fin n` forms `finFoldl_zero_add_error_le_of_approx` and
`IsRoundingModel.isFinite_of_isFinite_finFoldl_add` (a `Fin.foldl` loop, `∑ i` sums) are derived
from the list versions.

The statements are pure real analysis: no NumLean types, only an interpretation `toReal`, a
finiteness predicate and a rounding model `IsRoundingModel`.
-/

namespace NumLean.Rounding

section Loop

variable {α : Type*} {R : Type*} [Add R] [Sub R] [Mul R] [Div R] [Zero R]
  {toReal : R → ℝ} {IsFinite : R → Prop} {u η : ℝ}

/-- The left-to-right dot product loop `acc := 0; acc := acc + p a * q a`. -/
def dotLoop (l : List α) (p q : α → R) : R := l.foldl (fun acc a => acc + p a * q a) 0

/-- The underflow term `(1 + γ_{N-1}) N η` of a sum of `N` rounded products: each product errs by
`η` absolutely, and the `N - 1` additions amplify the sum of these errors by `1 + γ_{N-1}`. -/
noncomputable def loopUnderflow (u η : ℝ) (N : ℕ) : ℝ := (1 + gamma u (N - 1)) * N * η

theorem loopUnderflow_nonneg {u η : ℝ} {N : ℕ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hn : GammaValid u (N - 1)) : 0 ≤ loopUnderflow u η N := by
  have := gamma_nonneg hu hn
  unfold loopUnderflow
  positivity

/-- A finite loop result has a finite initial value and finite terms (non-finite values propagate
through `+`). -/
theorem IsRoundingModel.isFinite_of_isFinite_foldl_add (hR : IsRoundingModel toReal IsFinite u η)
    (l : List α) (h : α → R) (init : R)
    (hfin : IsFinite (l.foldl (fun acc a => acc + h a) init)) :
    IsFinite init ∧ ∀ a ∈ l, IsFinite (h a) := by
  induction l generalizing init with
  | nil => exact ⟨hfin, fun _ h => by simp at h⟩
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := ih (init + h a) hfin
    obtain ⟨h3, h4⟩ := hR.isFinite_add h1
    refine ⟨h3, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h4
    · exact h2 b hb

/-- **Loop summation of approximate terms.** If each computed term `h a` approximates `g a`
within `ε a`, the loop `acc := 0; acc := acc + h a` approximates `Σ g a` within
`γ_{N-1} Σ (|g a| + ε a) + Σ ε a` (the first addition `0 + h a₀` is exact). -/
theorem foldl_zero_add_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    (l : List α) (h : α → R) (g ε : α → ℝ)
    (hleaf : ∀ a ∈ l, IsFinite (h a) → |toReal (h a) - g a| ≤ ε a)
    (hfin : IsFinite (l.foldl (fun acc a => acc + h a) 0))
    (hn : GammaValid u (l.length - 1)) :
    |toReal (l.foldl (fun acc a => acc + h a) 0) - (l.map g).sum|
      ≤ gamma u (l.length - 1) * (l.map fun a => |g a| + ε a).sum + (l.map ε).sum := by
  cases l with
  | nil => simp [hR.toReal_zero]
  | cons a₀ as =>
    simp only [List.length_cons, Nat.add_sub_cancel] at hn ⊢
    let F : Option α → R := fun o => o.elim (0 + h a₀) h
    let G : Option α → ℝ := fun o => o.elim (g a₀) g
    let E : Option α → ℝ := fun o => o.elim (ε a₀) ε
    let t : SumTree (Option α) := SumTree.sequential (.leaf none) (as.map some)
    have heval : t.eval F = (a₀ :: as).foldl (fun acc a => acc + h a) 0 := by
      simp only [t, SumTree.eval_sequential, List.foldl_map, List.foldl_cons, SumTree.eval]
      rfl
    have hdepth : t.depth = as.length := by
      simp [t, SumTree.depth_sequential, SumTree.depth]
    have hleaves : ∀ K : α → ℝ, t.eval (fun o => o.elim (K a₀) K)
        = ((a₀ :: as).map K).sum := by
      intro K
      simp [t, SumTree.eval_eq_sum_leaves, SumTree.leaves_sequential, SumTree.leaves,
        List.map_map, Function.comp_def]
    rw [← heval] at hfin ⊢
    have hleaf' : t.All fun o => IsFinite (F o) → |toReal (F o) - G o| ≤ E o := by
      refine SumTree.all_sequential (t := .leaf none) ?_ ?_
      · intro hf
        show |toReal (0 + h a₀) - g a₀| ≤ ε a₀
        rw [hR.toReal_zero_add hf]
        exact hleaf a₀ (List.mem_cons_self ..) (hR.isFinite_add hf).2
      · intro o ho
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
        exact hleaf a (List.mem_cons_of_mem _ ha)
    have := SumTree.eval_error_le_of_approx hR G E t hleaf' hfin (by rw [hdepth]; exact hn)
    rw [hdepth, hleaves g, hleaves ε] at this
    have e3 : t.eval (fun o => |G o| + E o) = ((a₀ :: as).map fun a => |g a| + ε a).sum := by
      have := hleaves (fun a => |g a| + ε a)
      rw [← this]
      congr 1
      funext o
      cases o <;> rfl
    rw [e3] at this
    exact this

/-- `Fin.foldl` form of `IsRoundingModel.isFinite_of_isFinite_foldl_add`: a finite loop result
`Fin.foldl n (fun s i => s + h i) init` has a finite initial value and finite terms. -/
theorem IsRoundingModel.isFinite_of_isFinite_finFoldl_add
    (hR : IsRoundingModel toReal IsFinite u η) {n : ℕ} (h : Fin n → R) (init : R)
    (hfin : IsFinite (Fin.foldl n (fun s i => s + h i) init)) :
    IsFinite init ∧ ∀ i, IsFinite (h i) := by
  rw [Fin.foldl_eq_finRange_foldl] at hfin
  obtain ⟨h1, h2⟩ := hR.isFinite_of_isFinite_foldl_add (List.finRange n) h init hfin
  exact ⟨h1, fun i => h2 i (List.mem_finRange i)⟩

/-- **`Fin.foldl` loop summation of approximate terms.** If each computed term `h i` approximates
`g i` within `ε i`, the loop `acc := 0; acc := acc + h i` over `Fin n` approximates `Σ g i` within
`γ_{n-1} Σ (|g i| + ε i) + Σ ε i`. The `Fin n` form of `foldl_zero_add_error_le_of_approx`. -/
theorem finFoldl_zero_add_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    {n : ℕ} (h : Fin n → R) (g ε : Fin n → ℝ)
    (hleaf : ∀ i, IsFinite (h i) → |toReal (h i) - g i| ≤ ε i)
    (hfin : IsFinite (Fin.foldl n (fun s i => s + h i) 0))
    (hn : GammaValid u (n - 1)) :
    |toReal (Fin.foldl n (fun s i => s + h i) 0) - ∑ i, g i|
      ≤ gamma u (n - 1) * ∑ i, (|g i| + ε i) + ∑ i, ε i := by
  rw [Fin.foldl_eq_finRange_foldl] at hfin ⊢
  have := foldl_zero_add_error_le_of_approx hR (List.finRange n) h g ε
    (fun i _ => hleaf i) hfin (by simpa using hn)
  simpa [Fin.sum_univ_def] using this

/-- **Loop summation of exact terms.** `|fl(Σ h a) - Σ h a| ≤ γ_{N-1} Σ |h a|`. -/
theorem foldl_zero_add_error_le (hR : IsRoundingModel toReal IsFinite u η)
    (l : List α) (h : α → R)
    (hfin : IsFinite (l.foldl (fun acc a => acc + h a) 0))
    (hn : GammaValid u (l.length - 1)) :
    |toReal (l.foldl (fun acc a => acc + h a) 0) - (l.map fun a => toReal (h a)).sum|
      ≤ gamma u (l.length - 1) * (l.map fun a => |toReal (h a)|).sum := by
  have := foldl_zero_add_error_le_of_approx hR l h (fun a => toReal (h a))
    (fun _ => 0) (fun a _ _ => by simp) hfin hn
  simpa using this

/-- **Loop dot product.** For the terms `p a * q a`, `N = l.length` and `GammaValid u N`:
`|fl(Σ pₐ qₐ) - Σ pₐ qₐ| ≤ γ_N Σ |pₐ qₐ| + (1 + γ_{N-1}) N η`. -/
theorem dotLoop_error_le (hR : IsRoundingModel toReal IsFinite u η)
    (l : List α) (p q : α → R)
    (hfin : IsFinite (dotLoop l p q))
    (hn : GammaValid u l.length) :
    let N := l.length
    let γ := gamma u N
    let S := (l.map fun a => toReal (p a) * toReal (q a)).sum
    let T := (l.map fun a => |toReal (p a) * toReal (q a)|).sum
    |toReal (dotLoop l p q) - S| ≤ γ * T + loopUnderflow u η N := by
  intro N γ S T
  simp only [S, T]
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have hn' : GammaValid u (l.length - 1) := GammaValid.mono hu (by omega) hn
  have := foldl_zero_add_error_le_of_approx hR l (fun a => p a * q a)
    (fun a => toReal (p a) * toReal (q a))
    (fun a => u * |toReal (p a) * toReal (q a)| + η) (fun a _ hf => hR.mul_error_le hf) hfin hn'
  set Y := (l.map fun a => |toReal (p a) * toReal (q a)|).sum with hYdef
  have hY : 0 ≤ Y := List.sum_nonneg (fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)
  have e1 : (l.map fun a => |toReal (p a) * toReal (q a)|
      + (u * |toReal (p a) * toReal (q a)| + η)).sum = (1 + u) * Y + l.length * η := by
    simp [hYdef, List.sum_map_add, List.sum_map_mul_left]
    ring
  have e2 : (l.map fun a => u * |toReal (p a) * toReal (q a)| + η).sum
      = u * Y + l.length * η := by
    simp [hYdef, List.sum_map_add, List.sum_map_mul_left]
  rw [e1, e2] at this
  have hγ := gamma_nonneg hu hn'
  unfold loopUnderflow
  refine this.trans ?_
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · have : l = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp [hYdef]
  · have hs := gamma_succ hu (k := l.length - 1) (by rw [Nat.sub_add_cancel hpos]; exact hn)
    rw [Nat.sub_add_cancel hpos] at hs
    nlinarith [mul_nonneg hγ hη, mul_nonneg (mul_nonneg hγ hη) (Nat.cast_nonneg l.length : (0 : ℝ) ≤ l.length),
      mul_nonneg hY (sub_nonneg.mpr hs)]

/-- **Loop of terms with two roundings each** (prototype `loop_two_err`): if each term is within
`γ₂ Pₐ + K` of `gₐ`, `|gₐ| ≤ Pₐ`, then with `(N + 2) u < 1` the loop is within
`γ_{N+1} Σ P + (1 + γ_{N-1}) N K` of `Σ g`. -/
theorem foldl_zero_add_error_le_of_gamma_two (hR : IsRoundingModel toReal IsFinite u η)
    (l : List α) (h : α → R) (g P : α → ℝ) (K : ℝ) (_hK : 0 ≤ K)
    (hg : ∀ a ∈ l, |g a| ≤ P a)
    (hleaf : ∀ a ∈ l, IsFinite (h a) → |toReal (h a) - g a| ≤ gamma u 2 * P a + K)
    (hfin : IsFinite (l.foldl (fun acc a => acc + h a) 0))
    (hn : GammaValid u (l.length + 2)) :
    let N := l.length
    |toReal (l.foldl (fun acc a => acc + h a) 0) - (l.map g).sum|
      ≤ gamma u (N + 1) * (l.map P).sum + loopUnderflow u K N := by
  intro N
  have hu := hR.u_nonneg
  have hn1 : GammaValid u (l.length - 1) := GammaValid.mono hu (by omega) hn
  have hu2 : GammaValid u 2 := GammaValid.mono hu (by omega) hn
  have hγ := gamma_nonneg hu hn1
  have hγ2 := gamma_nonneg hu hu2
  have := foldl_zero_add_error_le_of_approx hR l h g
    (fun a => gamma u 2 * P a + K) hleaf hfin hn1
  set S := (l.map P).sum with hS
  have hp : ∀ a ∈ l, 0 ≤ P a := fun a ha => le_trans (abs_nonneg _) (hg a ha)
  have hP : 0 ≤ S := List.sum_nonneg (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hp a ha)
  have e1 : (l.map fun a => |g a| + (gamma u 2 * P a + K)).sum
      ≤ (1 + gamma u 2) * S + l.length * K := by
    have : (l.map fun a => |g a| + (gamma u 2 * P a + K)).sum
        ≤ (l.map fun a => (1 + gamma u 2) * P a + K).sum :=
      List.sum_le_sum fun a ha => by have := hg a ha; linarith
    refine this.trans (le_of_eq ?_)
    simp [hS, List.sum_map_add, List.sum_map_mul_left]
  have e2 : (l.map fun a => gamma u 2 * P a + K).sum = gamma u 2 * S + l.length * K := by
    simp [hS, List.sum_map_add, List.sum_map_mul_left]
  rw [e2] at this
  have h3 := mul_le_mul_of_nonneg_left e1 hγ
  unfold loopUnderflow
  refine this.trans ?_
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · have : l = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp [hS]
  · have hab : GammaValid u (l.length - 1 + 2) := GammaValid.mono hu (by omega) hn
    have hc := gamma_add_le hu (a := l.length - 1) (b := 2) hab
    rw [show l.length - 1 + 2 = l.length + 1 by omega] at hc
    have : ((1 + gamma u (l.length - 1)) * (1 + gamma u 2) - 1) * S
        ≤ gamma u (l.length + 1) * S :=
      mul_le_mul_of_nonneg_right hc hP
    nlinarith

end Loop

section Max

variable {R : Type*} {toReal : R → ℝ} {IsFinite : R → Prop} {mx : R → R → R}

/-- **The max loop.** A `max` that preserves finiteness and is exact on finite operands
(`toReal (mx a b) = max (toReal a) (toReal b)`) folded over finite `y` from a finite `m₀` is finite,
bounds `m₀` and every `yᵢ`, and equals `m₀` or some `yᵢ`. -/
theorem foldl_max_spec (hfin : ∀ {a b : R}, IsFinite a → IsFinite b → IsFinite (mx a b))
    (hexact : ∀ {a b : R}, IsFinite a → IsFinite b → toReal (mx a b) = max (toReal a) (toReal b))
    {n : ℕ} (y : Fin n → R) (hy : ∀ i, IsFinite (y i)) (m₀ : R) (h₀ : IsFinite m₀) :
    let m := Fin.foldl n (fun m i => mx m (y i)) m₀
    IsFinite m ∧ toReal m₀ ≤ toReal m ∧ (∀ i, toReal (y i) ≤ toReal m) ∧
      (toReal m = toReal m₀ ∨ ∃ i, toReal m = toReal (y i)) := by
  dsimp only
  induction n generalizing m₀ with
  | zero => simp [Fin.foldl_zero, h₀]
  | succ n ih =>
    rw [Fin.foldl_succ]
    have hm := hfin h₀ (hy 0)
    have hmx := hexact h₀ (hy 0)
    obtain ⟨hf, hle, hall, hor⟩ := ih (fun i => y i.succ) (fun i => hy i.succ) _ hm
    refine ⟨hf, ?_, ?_, ?_⟩
    · exact (le_max_left _ _).trans (hmx ▸ hle)
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (le_max_right _ _).trans (hmx ▸ hle)
      · exact hall i
    · rcases hor with h | ⟨i, hi⟩
      · rw [h, hmx]
        rcases le_total (toReal m₀) (toReal (y 0)) with hl | hl
        · exact Or.inr ⟨0, max_eq_right hl⟩
        · exact Or.inl (max_eq_left hl)
      · exact Or.inr ⟨i.succ, hi⟩

end Max

end NumLean.Rounding
