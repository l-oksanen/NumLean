module

public import NumLean.Mathlib.Rounding.Approx
@[expose] public section

/-!
# Left-to-right loop sums from `0`

The accumulation loop `let mut acc := 0; for a in l do acc := acc + h a` of the reference kernel
bodies is `l.foldl (fun acc a => acc + h a) 0`. Its first addition `0 + h a₀` is exact (the
hypothesis `hzero_add`, the rounding-model law `0 + a`), so the loop is a summation tree of depth
`l.length - 1` and the bounds of `Approx` and `SumOrders` apply. This is a port of the prototype
`LeanRounding/BLAS.lean` (`loopSum_err`, `sum_err`, `dot_err`) and `Complex.lean` (`loop_two_err`)
from `Fin n` to an arbitrary list `l`.

The statements are pure real analysis: no NumLean types, only an interpretation `toReal`, a
finiteness predicate and a rounding model `IsRoundingModel`.
-/

namespace NumLean.Rounding

namespace SumTree

variable {α : Type*}

theorem All_sequential {p : α → Prop} {t : SumTree α} (ht : t.All p) {xs : List α}
    (hxs : ∀ a ∈ xs, p a) : (sequential t xs).All p := by
  induction xs generalizing t with
  | nil => exact ht
  | cons a as ih =>
    exact ih (t := node t (leaf a)) ⟨ht, hxs a (List.mem_cons_self ..)⟩
      (fun b hb => hxs b (List.mem_cons_of_mem _ hb))

end SumTree

section Loop

theorem sum_map_affine {α : Type*} (l : List α) (c K : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a + K).sum = c * (l.map f).sum + l.length * K := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

variable {α : Type*} {R : Type*} [Add R] [Sub R] [Mul R] [Div R] [Zero R]
  {toReal : R → ℝ} {IsFinite : R → Prop} {u η : ℝ}

omit [Zero R] in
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
    (hzero : toReal (0 : R) = 0)
    (hzero_add : ∀ {a : R}, IsFinite (0 + a) → toReal (0 + a) = toReal a)
    (l : List α) (h : α → R) (g ε : α → ℝ)
    (hleaf : ∀ a ∈ l, IsFinite (h a) → |toReal (h a) - g a| ≤ ε a)
    (hfin : IsFinite (l.foldl (fun acc a => acc + h a) 0))
    (hn : ((l.length - 1 : ℕ) : ℝ) * u < 1) :
    |toReal (l.foldl (fun acc a => acc + h a) 0) - (l.map g).sum|
      ≤ gamma u (l.length - 1) * (l.map fun a => |g a| + ε a).sum + (l.map ε).sum := by
  cases l with
  | nil => simp [hzero]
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
    have hleaves : ∀ K : α → ℝ, t.sumLeaves (fun o => o.elim (K a₀) K)
        = ((a₀ :: as).map K).sum := by
      intro K
      simp [t, SumTree.sumLeaves_sequential, SumTree.sumLeaves, List.map_map, Function.comp_def]
    rw [← heval] at hfin ⊢
    have hleaf' : t.All fun o => IsFinite (F o) → |toReal (F o) - G o| ≤ E o := by
      refine SumTree.All_sequential (t := .leaf none) ?_ ?_
      · intro hf
        show |toReal (0 + h a₀) - g a₀| ≤ ε a₀
        rw [hzero_add hf]
        exact hleaf a₀ (List.mem_cons_self ..) (hR.isFinite_add hf).2
      · intro o ho
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
        exact hleaf a (List.mem_cons_of_mem _ ha)
    have := SumTree.eval_error_le_of_approx hR G E t hleaf' hfin (by rw [hdepth]; exact hn)
    rw [hdepth, hleaves g, hleaves ε] at this
    have e3 : t.sumLeaves (fun o => |G o| + E o) = ((a₀ :: as).map fun a => |g a| + ε a).sum := by
      have := hleaves (fun a => |g a| + ε a)
      rw [← this]
      congr 1
      funext o
      cases o <;> rfl
    rw [e3] at this
    exact this

/-- **Loop summation of exact terms.** `|fl(Σ h a) - Σ h a| ≤ γ_{N-1} Σ |h a|`. -/
theorem foldl_zero_add_error_le (hR : IsRoundingModel toReal IsFinite u η)
    (hzero : toReal (0 : R) = 0)
    (hzero_add : ∀ {a : R}, IsFinite (0 + a) → toReal (0 + a) = toReal a)
    (l : List α) (h : α → R)
    (hfin : IsFinite (l.foldl (fun acc a => acc + h a) 0))
    (hn : ((l.length - 1 : ℕ) : ℝ) * u < 1) :
    |toReal (l.foldl (fun acc a => acc + h a) 0) - (l.map fun a => toReal (h a)).sum|
      ≤ gamma u (l.length - 1) * (l.map fun a => |toReal (h a)|).sum := by
  have := foldl_zero_add_error_le_of_approx hR hzero hzero_add l h (fun a => toReal (h a))
    (fun _ => 0) (fun a _ _ => by simp) hfin hn
  simpa using this

/-- **Loop dot product.** For the terms `p a * q a`, `(N : ℝ) * u < 1`:
`|fl(Σ pₐ qₐ) - Σ pₐ qₐ| ≤ γ_N Σ |pₐ qₐ| + (1 + γ_{N-1}) N η`. -/
theorem foldl_zero_add_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    (hzero : toReal (0 : R) = 0)
    (hzero_add : ∀ {a : R}, IsFinite (0 + a) → toReal (0 + a) = toReal a)
    (l : List α) (p q : α → R)
    (hfin : IsFinite (l.foldl (fun acc a => acc + p a * q a) 0))
    (hn : (l.length : ℝ) * u < 1) :
    |toReal (l.foldl (fun acc a => acc + p a * q a) 0)
        - (l.map fun a => toReal (p a) * toReal (q a)).sum|
      ≤ gamma u l.length * (l.map fun a => |toReal (p a) * toReal (q a)|).sum
        + (1 + gamma u (l.length - 1)) * l.length * η := by
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have hn' : ((l.length - 1 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hn
  have := foldl_zero_add_error_le_of_approx hR hzero hzero_add l (fun a => p a * q a)
    (fun a => toReal (p a) * toReal (q a))
    (fun a => u * |toReal (p a) * toReal (q a)| + η) (fun a _ hf => hR.mul_error_le hf) hfin hn'
  set Y := (l.map fun a => |toReal (p a) * toReal (q a)|).sum with hYdef
  have hY : 0 ≤ Y := List.sum_nonneg (fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)
  have e1 : (l.map fun a => |toReal (p a) * toReal (q a)|
      + (u * |toReal (p a) * toReal (q a)| + η)).sum = (1 + u) * Y + l.length * η := by
    rw [← sum_map_affine]
    exact congrArg List.sum (List.map_congr_left fun a _ => by ring)
  have e2 : (l.map fun a => u * |toReal (p a) * toReal (q a)| + η).sum
      = u * Y + l.length * η := sum_map_affine ..
  rw [e1, e2] at this
  have hγ := gamma_nonneg hu hn'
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
    (hzero : toReal (0 : R) = 0)
    (hzero_add : ∀ {a : R}, IsFinite (0 + a) → toReal (0 + a) = toReal a)
    (l : List α) (h : α → R) (g P : α → ℝ) (K : ℝ) (_hK : 0 ≤ K)
    (hg : ∀ a ∈ l, |g a| ≤ P a)
    (hleaf : ∀ a ∈ l, IsFinite (h a) → |toReal (h a) - g a| ≤ gamma u 2 * P a + K)
    (hfin : IsFinite (l.foldl (fun acc a => acc + h a) 0))
    (hn : ((l.length + 2 : ℕ) : ℝ) * u < 1) :
    |toReal (l.foldl (fun acc a => acc + h a) 0) - (l.map g).sum|
      ≤ gamma u (l.length + 1) * (l.map P).sum + (1 + gamma u (l.length - 1)) * l.length * K := by
  have hu := hR.u_nonneg
  have hn1 : ((l.length - 1 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hn
  have hu2 : ((2 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hn
  have hγ := gamma_nonneg hu hn1
  have hγ2 := gamma_nonneg hu hu2
  have := foldl_zero_add_error_le_of_approx hR hzero hzero_add l h g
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
    exact this.trans (le_of_eq (sum_map_affine ..))
  have e2 : (l.map fun a => gamma u 2 * P a + K).sum = gamma u 2 * S + l.length * K :=
    sum_map_affine ..
  rw [e2] at this
  have h3 := mul_le_mul_of_nonneg_left e1 hγ
  refine this.trans ?_
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · have : l = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp [hS]
  · have hab : ((l.length - 1 + 2 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hn
    have hc := gamma_add_le hu (a := l.length - 1) (b := 2) hab
    rw [show l.length - 1 + 2 = l.length + 1 by omega] at hc
    have : ((1 + gamma u (l.length - 1)) * (1 + gamma u 2) - 1) * S
        ≤ gamma u (l.length + 1) * S :=
      mul_le_mul_of_nonneg_right hc hP
    nlinarith

end Loop

end NumLean.Rounding
