/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Fused
public import NumLean.Rounding.ScalarLemmas
public import NumLean.Rounding.Internal.Fused

@[expose] public section

/-!
# Error bounds of the fused folds

The rounding error of sums of products in which every term is added by one fused multiply-add,
for every scalar with `LawfulRoundingROps` (the floats, and the exact models with `u = η = 0`). The
laws used are `LawfulRoundingROps.isFinite_fma` and `LawfulRoundingROps.fma_error_le`: `fma a b c` is
`a * b + c` with **one** rounding. Write `u` for `unitRoundoff R`, `η` for `underflowBound R` and
`γₖ = Rounding.gamma u k`.

## The fold

For `s = fmaLoop l p q init` (`acc := init; acc := fma (p a) (q a) acc`), `N = l.length`,
`S = Σ pₐ qₐ` and `T = Σ |pₐ qₐ|`, with `N u < 1` and `s` finite:

* `fmaLoop_error_le`: `|s - (init + S)| ≤ γ_N (|init| + T) + (1 + γ_{N-1}) N η`;
* `fmaLoop_zero_error_le`: from `0`, `|s - S| ≤ γ_N T + (1 + γ_{N-1}) N η`;
* `fmaSum_error_le`, `fmaSum_zero_error_le`: the same for the recursion `fmaSum a b init n`, with sums
  over `Finset.range n`;
* `finFoldl_fma_error_le`, `finFoldl_fma_zero_error_le`: the same for
  `Fin.foldl n (fun acc i => fma (a i) (b i) acc) init`, with sums over `Fin n`;
* `isFinite_of_isFinite_fmaLoop`, `isFinite_of_isFinite_fmaSum`, `isFinite_of_isFinite_finFoldl_fma`:
  a finite result has a finite initial value and finite factors.

The constant is `γ_N`: a term goes through its own rounding and those of the later terms, so the
first term is rounded `N` times and no term is rounded more. The unfused loop
`acc := acc + p a * q a` from `0` (`Rounding.dotLoop_error_le`) has the same `γ_N`, since its first
addition `0 + p a * q a` is exact; from a nonzero initial value it has `γ_{N+1}` on the products,
where the fused fold keeps `γ_N`. The underflow term is the `Rounding.loopUnderflow u η N` of the
unfused loop: one `η` for every `fma`, amplified by the later roundings.

## Entries computed with `fma`

* `fma_error_le_abs`: `|fma a x y - (a x + y)| ≤ u (|a x| + |y|) + η`, one rounding;
* `fma_axpy_error_le`: the same as the bound `γ₂ (|a x| + |y|) + (1 + u) η` of
  `LawfulRoundingTensorRingOps.tensorAxpy_error_le`, which the fused `axpy` satisfies with room;
* `fma_ger_error_le`: `fma (α * x) y A` within the bound of `tensorGer_error_le`;
* `fma_fused_error_le_of_approx`, `fma_mul_fused_error_le_of_approx`, `mul_fused_error_le_of_approx`:
  the entries `fma α acc w`, `fma β c (α * acc)` and `α * acc` of `gemv`/`gemm`, for an accumulator
  `acc` with the bound of a fused fold of `N` terms, within
  `γ_{N+2} (|α| T + |β c|) + Rounding.gemvUnderflow u η N |α|`, the bound of `tensorGemv_error_le`;
* `fma_fmaSum_mul_error_le`, `fma_mul_fmaSum_error_le`, `mul_fmaSum_error_le`: these at
  `acc = fmaSum a b 0 n`.

## The kernel folds these bounds are for

The float kernels of `NumLean/Kernel/` add every term of a product by one `fma`, and their
`TensorRingOps` instances have to satisfy `LawfulRoundingTensorRingOps`:

* `KernelLang.Update.fmaSum f g n` (the fused fold of the products, `Kernel/Lib/Update.lean`) and
  `KernelLang.Gemm.entry A B J K i j n` (the entry of `gemmTiled` and `gemmRegB`,
  `Kernel/Lib/Gemm/Tiled.lean`) are `Rounding.fmaSum a b 0 n`, the same recursion: `fmaSum_zero_error_le`;
* the updates `a x + y` (`updN .axpy`, `axpySelfN`) store `fma a x y`: `fma_axpy_error_le`;
* `gerS` stores `fma (alpha * x) y A`: `fma_ger_error_le`;
* a matrix-vector product in place stores `fma alpha acc (beta * y)`: `fma_fmaSum_mul_error_le`;
* the products through layouts (`Kernel/Ops/`: `gemvRef`, `gemm`) scale the fold by `alpha` and store
  `alpha * acc` (`beta = none`: `mul_fmaSum_error_le`) or `fma β c (alpha * acc)`
  (`beta = some β`: `fma_mul_fmaSum_error_le`).

The proofs of the steps, as real analysis, are in `NumLean/Rounding/Internal/Fused.lean`.
-/

namespace NumLean.Rounding.Lemmas

open NumLean.Rounding NumLean.LawfulRoundingROps

universe v w

variable {R : Type v} [ROps R]

/-! ## The folds as one another -/

/-- The recursion `fmaSum` is the list loop over `List.range n`. -/
theorem fmaSum_eq_fmaLoop (a b : ℕ → R) (init : R) (n : ℕ) :
    fmaSum a b init n = fmaLoop (List.range n) a b init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fmaSum, ih]
    simp [fmaLoop, List.range_succ]

/-- The `Fin.foldl` loop is the list loop over `List.finRange n`. -/
theorem finFoldl_fma_eq_fmaLoop {n : ℕ} (a b : Fin n → R) (init : R) :
    Fin.foldl n (fun acc i => ROps.fma (a i) (b i) acc) init
      = fmaLoop (List.finRange n) a b init := by
  rw [Fin.foldl_eq_finRange_foldl, fmaLoop]

/-- The sum of a list over `List.range n` as a sum over `Finset.range n`. -/
theorem sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

variable [ToReal R] [LawfulRoundingROps R]

/-! ## Finiteness -/

section Finite

variable {α : Type w}

/-- A finite fused loop has a finite initial value and finite factors (non-finite values propagate
through `fma`). -/
theorem isFinite_of_isFinite_fmaLoop (l : List α) (p q : α → R) (init : R)
    (hfin : ROps.IsFinite (fmaLoop l p q init)) :
    ROps.IsFinite init ∧ ∀ a ∈ l, ROps.IsFinite (p a) ∧ ROps.IsFinite (q a) := by
  induction l generalizing init with
  | nil => exact ⟨hfin, fun _ h => by simp at h⟩
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := ih (ROps.fma (p a) (q a) init) hfin
    obtain ⟨hp, hq, hi⟩ := isFinite_fma h1
    refine ⟨hi, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hp, hq⟩
    · exact h2 b hb

/-- A finite `fmaSum a b init n` has a finite initial value and finite factors `a k`, `b k`,
`k < n`. -/
theorem isFinite_of_isFinite_fmaSum (a b : ℕ → R) (init : R) (n : ℕ)
    (hfin : ROps.IsFinite (fmaSum a b init n)) :
    ROps.IsFinite init ∧ ∀ k < n, ROps.IsFinite (a k) ∧ ROps.IsFinite (b k) := by
  rw [fmaSum_eq_fmaLoop] at hfin
  obtain ⟨h1, h2⟩ := isFinite_of_isFinite_fmaLoop _ a b init hfin
  exact ⟨h1, fun k hk => h2 k (List.mem_range.mpr hk)⟩

/-- A finite `Fin.foldl` fused loop has a finite initial value and finite factors. -/
theorem isFinite_of_isFinite_finFoldl_fma {n : ℕ} (a b : Fin n → R) (init : R)
    (hfin : ROps.IsFinite (Fin.foldl n (fun acc i => ROps.fma (a i) (b i) acc) init)) :
    ROps.IsFinite init ∧ ∀ i, ROps.IsFinite (a i) ∧ ROps.IsFinite (b i) := by
  rw [finFoldl_fma_eq_fmaLoop] at hfin
  obtain ⟨h1, h2⟩ := isFinite_of_isFinite_fmaLoop _ a b init hfin
  exact ⟨h1, fun i => h2 i (List.mem_finRange i)⟩

end Finite

/-! ## The fold -/

section Fold

variable {α : Type w}

/-- **The fused loop from an initial value.** With `N = l.length` and `N u < 1`:
`|fl(init + Σ pₐ qₐ) - (init + Σ pₐ qₐ)| ≤ γ_N (|init| + Σ |pₐ qₐ|) + (1 + γ_{N-1}) N η`. -/
theorem fmaLoop_error_le (l : List α) (p q : α → R) (init : R)
    (hfin : ROps.IsFinite (fmaLoop l p q init))
    (hn : GammaValid (unitRoundoff R) l.length) :
    let N := l.length
    let u := unitRoundoff R
    let η := underflowBound R
    let S := (l.map fun a => toReal (p a) * toReal (q a)).sum
    let T := (l.map fun a => |toReal (p a) * toReal (q a)|).sum
    |toReal (fmaLoop l p q init) - (toReal init + S)|
      ≤ gamma u N * (|toReal init| + T) + loopUnderflow u η N := by
  dsimp only
  have hu := unitRoundoff_nonneg (R := R)
  have hη := underflowBound_nonneg (R := R)
  induction l using List.reverseRecOn with
  | nil => simp [fmaLoop, loopUnderflow]
  | append_singleton l a ih =>
    have e : fmaLoop (l ++ [a]) p q init = ROps.fma (p a) (q a) (fmaLoop l p q init) := by
      simp [fmaLoop]
    rw [e] at hfin ⊢
    simp only [List.length_append, List.length_singleton] at hn
    have ih := ih (isFinite_fma hfin).2.2 (hn.mono hu (Nat.le_succ _))
    simp only [List.length_append, List.length_singleton, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact Internal.Rounding.fma_step_error_le hu hη hn (List.abs_sum_map_le l _)
      (fma_error_le hfin) ih

/-- **The fused loop from `0`.** With `N = l.length` and `N u < 1`:
`|fl(Σ pₐ qₐ) - Σ pₐ qₐ| ≤ γ_N Σ |pₐ qₐ| + (1 + γ_{N-1}) N η`. -/
theorem fmaLoop_zero_error_le (l : List α) (p q : α → R)
    (hfin : ROps.IsFinite (fmaLoop l p q 0))
    (hn : GammaValid (unitRoundoff R) l.length) :
    let N := l.length
    let u := unitRoundoff R
    let η := underflowBound R
    let S := (l.map fun a => toReal (p a) * toReal (q a)).sum
    let T := (l.map fun a => |toReal (p a) * toReal (q a)|).sum
    |toReal (fmaLoop l p q 0) - S| ≤ gamma u N * T + loopUnderflow u η N := by
  have := fmaLoop_error_le l p q 0 hfin hn
  simpa [toReal_zero] using this

/-- **The fused sum from an initial value.** With `n u < 1`:
`|fl(init + Σ_{k<n} aₖ bₖ) - (init + Σ_{k<n} aₖ bₖ)| ≤ γₙ (|init| + Σ_{k<n} |aₖ bₖ|) + (1 + γₙ₋₁) n η`. -/
theorem fmaSum_error_le (a b : ℕ → R) (init : R) (n : ℕ)
    (hfin : ROps.IsFinite (fmaSum a b init n))
    (hn : GammaValid (unitRoundoff R) n) :
    let u := unitRoundoff R
    let η := underflowBound R
    let S := ∑ k ∈ Finset.range n, toReal (a k) * toReal (b k)
    let T := ∑ k ∈ Finset.range n, |toReal (a k) * toReal (b k)|
    |toReal (fmaSum a b init n) - (toReal init + S)|
      ≤ gamma u n * (|toReal init| + T) + loopUnderflow u η n := by
  dsimp only
  rw [fmaSum_eq_fmaLoop] at hfin ⊢
  have := fmaLoop_error_le (List.range n) a b init hfin (by simpa using hn)
  simpa [sum_map_range] using this

/-- **The fused sum from `0`**: the fold of `Update.fmaSum` and `Gemm.entry`. With `n u < 1`:
`|fl(Σ_{k<n} aₖ bₖ) - Σ_{k<n} aₖ bₖ| ≤ γₙ Σ_{k<n} |aₖ bₖ| + (1 + γₙ₋₁) n η`. -/
theorem fmaSum_zero_error_le (a b : ℕ → R) (n : ℕ)
    (hfin : ROps.IsFinite (fmaSum a b 0 n))
    (hn : GammaValid (unitRoundoff R) n) :
    let u := unitRoundoff R
    let η := underflowBound R
    let S := ∑ k ∈ Finset.range n, toReal (a k) * toReal (b k)
    let T := ∑ k ∈ Finset.range n, |toReal (a k) * toReal (b k)|
    |toReal (fmaSum a b 0 n) - S| ≤ gamma u n * T + loopUnderflow u η n := by
  have := fmaSum_error_le a b 0 n hfin hn
  simpa [toReal_zero] using this

/-- **The `Fin.foldl` fused loop from an initial value.** With `n u < 1`:
`|fl(init + Σᵢ aᵢ bᵢ) - (init + Σᵢ aᵢ bᵢ)| ≤ γₙ (|init| + Σᵢ |aᵢ bᵢ|) + (1 + γₙ₋₁) n η`. -/
theorem finFoldl_fma_error_le {n : ℕ} (a b : Fin n → R) (init : R)
    (hfin : ROps.IsFinite (Fin.foldl n (fun acc i => ROps.fma (a i) (b i) acc) init))
    (hn : GammaValid (unitRoundoff R) n) :
    let u := unitRoundoff R
    let η := underflowBound R
    let S := ∑ i, toReal (a i) * toReal (b i)
    let T := ∑ i, |toReal (a i) * toReal (b i)|
    |toReal (Fin.foldl n (fun acc i => ROps.fma (a i) (b i) acc) init) - (toReal init + S)|
      ≤ gamma u n * (|toReal init| + T) + loopUnderflow u η n := by
  dsimp only
  rw [finFoldl_fma_eq_fmaLoop] at hfin ⊢
  have := fmaLoop_error_le (List.finRange n) a b init hfin (by simpa using hn)
  simpa [Fin.sum_univ_def] using this

/-- **The `Fin.foldl` fused loop from `0`.** With `n u < 1`:
`|fl(Σᵢ aᵢ bᵢ) - Σᵢ aᵢ bᵢ| ≤ γₙ Σᵢ |aᵢ bᵢ| + (1 + γₙ₋₁) n η`. -/
theorem finFoldl_fma_zero_error_le {n : ℕ} (a b : Fin n → R)
    (hfin : ROps.IsFinite (Fin.foldl n (fun acc i => ROps.fma (a i) (b i) acc) 0))
    (hn : GammaValid (unitRoundoff R) n) :
    let u := unitRoundoff R
    let η := underflowBound R
    let S := ∑ i, toReal (a i) * toReal (b i)
    let T := ∑ i, |toReal (a i) * toReal (b i)|
    |toReal (Fin.foldl n (fun acc i => ROps.fma (a i) (b i) acc) 0) - S|
      ≤ gamma u n * T + loopUnderflow u η n := by
  have := finFoldl_fma_error_le a b 0 hfin hn
  simpa [toReal_zero] using this

end Fold

/-! ## Entries computed with `fma` -/

section Entries

/-- `fma a x y` as `a * x + y`, one rounding: `|fl(a x + y) - (a x + y)| ≤ u (|a x| + |y|) + η`. -/
theorem fma_error_le_abs {a x y : R} (hfin : ROps.IsFinite (ROps.fma a x y)) :
    |toReal (ROps.fma a x y) - (toReal a * toReal x + toReal y)|
      ≤ unitRoundoff R * (|toReal a * toReal x| + |toReal y|) + underflowBound R := by
  have h := fma_error_le hfin
  have := mul_le_mul_of_nonneg_left (abs_add_le (toReal a * toReal x) (toReal y))
    (unitRoundoff_nonneg (R := R))
  linarith

/-- **Fused `axpy`**: `fma a x y` satisfies the bound of the unfused `y + a * x`
(`LawfulRoundingTensorRingOps.tensorAxpy_error_le`),
`|fl(y + a x) - (y + a x)| ≤ γ₂ (|a x| + |y|) + (1 + u) η`. The sharp bound of the one rounding is
`fma_error_le_abs`. -/
theorem fma_axpy_error_le {a x y : R} (hfin : ROps.IsFinite (ROps.fma a x y))
    (hu2 : GammaValid (unitRoundoff R) 2) :
    let u := unitRoundoff R
    let η := underflowBound R
    |toReal (ROps.fma a x y) - (toReal y + toReal a * toReal x)|
      ≤ gamma u 2 * (|toReal a * toReal x| + |toReal y|) + (1 + u) * η := by
  dsimp only
  have hu := unitRoundoff_nonneg (R := R)
  have hη := underflowBound_nonneg (R := R)
  have h := fma_error_le_abs hfin
  have h2 := mul_le_mul_of_nonneg_right (le_gamma hu (by norm_num) hu2)
    (add_nonneg (abs_nonneg (toReal a * toReal x)) (abs_nonneg (toReal y)))
  have h3 := mul_nonneg hu hη
  rw [add_comm (toReal y)]
  linarith

/-- **Fused `ger`**: `fma (α * x) y A` satisfies the bound of the unfused `A + α * x * y`
(`LawfulRoundingTensorRingOps.tensorGer_error_le`),
`|fl(A + α x y) - (A + α x y)| ≤ γ₃ (|α x y| + |A|) + (1 + u) ((1 + u) |y| + 1) η`. -/
theorem fma_ger_error_le {α x y A : R} (hfin : ROps.IsFinite (ROps.fma (α * x) y A))
    (hu3 : GammaValid (unitRoundoff R) 3) :
    let u := unitRoundoff R
    let η := underflowBound R
    |toReal (ROps.fma (α * x) y A) - (toReal A + toReal α * toReal x * toReal y)|
      ≤ gamma u 3 * (|toReal α * toReal x * toReal y| + |toReal A|)
        + (1 + u) * ((1 + u) * |toReal y| + 1) * η :=
  Internal.Rounding.fma_mul_error_le unitRoundoff_nonneg underflowBound_nonneg hu3
    (fma_error_le hfin) (mul_error_le (isFinite_fma hfin).1)

/-- **The `gemv`/`gemm` entry `fma α acc w`**, for an accumulator `acc` with the bound of a fused
fold of `N` terms (`|acc - S| ≤ γ_N T + loopUnderflow u η N`, `|S| ≤ T`) and a `w` within
`u |B| + η` of `B` (a product `β * y`, or `0`):
`|fl(α S + B) - (α S + B)| ≤ γ_{N+2} (|α| T + |B|) + gemvUnderflow u η N |α|`. -/
theorem fma_fused_error_le_of_approx {al acc w : R} {N : ℕ} {S T B : ℝ} (hST : |S| ≤ T)
    (hacc : ROps.IsFinite acc → |toReal acc - S|
      ≤ gamma (unitRoundoff R) N * T + loopUnderflow (unitRoundoff R) (underflowBound R) N)
    (hw : ROps.IsFinite w → |toReal w - B| ≤ unitRoundoff R * |B| + underflowBound R)
    (hfin : ROps.IsFinite (ROps.fma al acc w))
    (hn : GammaValid (unitRoundoff R) (N + 2)) :
    let u := unitRoundoff R
    let η := underflowBound R
    |toReal (ROps.fma al acc w) - (toReal al * S + B)|
      ≤ gamma u (N + 2) * (|toReal al| * T + |B|) + gemvUnderflow u η N |toReal al| := by
  obtain ⟨-, h2, h3⟩ := isFinite_fma hfin
  exact Internal.Rounding.fma_affine_error_le unitRoundoff_nonneg underflowBound_nonneg hn hST
    (fma_error_le hfin) (hw h3) (hacc h2)

/-- **The `gemv`/`gemm` entry `fma β c (α * acc)`**, for an accumulator `acc` with the bound of a
fused fold of `N` terms (`|acc - S| ≤ γ_N T + loopUnderflow u η N`, `|S| ≤ T`):
`|fl(α S + β c) - (α S + β c)| ≤ γ_{N+2} (|α| T + |β c|) + gemvUnderflow u η N |α|`. -/
theorem fma_mul_fused_error_le_of_approx {al be c acc : R} {N : ℕ} {S T : ℝ} (hST : |S| ≤ T)
    (hacc : ROps.IsFinite acc → |toReal acc - S|
      ≤ gamma (unitRoundoff R) N * T + loopUnderflow (unitRoundoff R) (underflowBound R) N)
    (hfin : ROps.IsFinite (ROps.fma be c (al * acc)))
    (hn : GammaValid (unitRoundoff R) (N + 2)) :
    let u := unitRoundoff R
    let η := underflowBound R
    |toReal (ROps.fma be c (al * acc)) - (toReal al * S + toReal be * toReal c)|
      ≤ gamma u (N + 2) * (|toReal al| * T + |toReal be * toReal c|)
        + gemvUnderflow u η N |toReal al| := by
  obtain ⟨-, -, h3⟩ := isFinite_fma hfin
  exact Internal.Rounding.fma_scaled_error_le unitRoundoff_nonneg underflowBound_nonneg hn hST
    (fma_error_le hfin) (mul_error_le h3) (hacc (isFinite_mul h3).2)

/-- **The `gemv`/`gemm` entry `α * acc`** (no destination term), for an accumulator `acc` with the
bound of a fused fold of `N` terms:
`|fl(α S) - α S| ≤ γ_{N+2} (|α| T) + gemvUnderflow u η N |α|`. -/
theorem mul_fused_error_le_of_approx {al acc : R} {N : ℕ} {S T : ℝ} (hST : |S| ≤ T)
    (hacc : ROps.IsFinite acc → |toReal acc - S|
      ≤ gamma (unitRoundoff R) N * T + loopUnderflow (unitRoundoff R) (underflowBound R) N)
    (hfin : ROps.IsFinite (al * acc))
    (hn : GammaValid (unitRoundoff R) (N + 2)) :
    let u := unitRoundoff R
    let η := underflowBound R
    |toReal (al * acc) - toReal al * S|
      ≤ gamma u (N + 2) * (|toReal al| * T) + gemvUnderflow u η N |toReal al| :=
  Internal.Rounding.mul_fused_error_le unitRoundoff_nonneg underflowBound_nonneg hn hST
    (mul_error_le hfin) (hacc (isFinite_mul hfin).2)

variable (a b : ℕ → R) (n : ℕ)

/-- The bound of `fmaSum a b 0 n` in the form of the hypothesis `hacc` of the entry lemmas. -/
theorem fmaSum_zero_approx (hn : GammaValid (unitRoundoff R) n)
    (hfin : ROps.IsFinite (fmaSum a b 0 n)) :
    |toReal (fmaSum a b 0 n) - ∑ k ∈ Finset.range n, toReal (a k) * toReal (b k)|
      ≤ gamma (unitRoundoff R) n * ∑ k ∈ Finset.range n, |toReal (a k) * toReal (b k)|
        + loopUnderflow (unitRoundoff R) (underflowBound R) n :=
  fmaSum_zero_error_le a b n hfin hn

/-- **The entry of a matrix-vector product in place**: `fma α (fmaSum a b 0 n) (β * y)`, with `(n + 2) u < 1`:
`|fl(α Σ aₖ bₖ + β y) - (α Σ aₖ bₖ + β y)| ≤ γₙ₊₂ (|α| Σ |aₖ bₖ| + |β y|) + gemvUnderflow u η n |α|`,
the bound of `LawfulRoundingTensorRingOps.tensorGemv_error_le`. -/
theorem fma_fmaSum_mul_error_le (al be y : R)
    (hfin : ROps.IsFinite (ROps.fma al (fmaSum a b 0 n) (be * y)))
    (hn : GammaValid (unitRoundoff R) (n + 2)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let S := ∑ k ∈ Finset.range n, toReal (a k) * toReal (b k)
    let T := ∑ k ∈ Finset.range n, |toReal (a k) * toReal (b k)|
    |toReal (ROps.fma al (fmaSum a b 0 n) (be * y)) - (toReal al * S + toReal be * toReal y)|
      ≤ gamma u (n + 2) * (|toReal al| * T + |toReal be * toReal y|)
        + gemvUnderflow u η n |toReal al| :=
  fma_fused_error_le_of_approx (Finset.abs_sum_le_sum_abs _ _)
    (fmaSum_zero_approx a b n (hn.mono unitRoundoff_nonneg (by omega)))
    (fun h => mul_error_le h) hfin hn

/-- **The entry of the products through layouts with a destination**:
`fma β c (α * fmaSum a b 0 n)`, with `(n + 2) u < 1`:
`|fl(α Σ aₖ bₖ + β c) - (α Σ aₖ bₖ + β c)| ≤ γₙ₊₂ (|α| Σ |aₖ bₖ| + |β c|) + gemvUnderflow u η n |α|`,
the bound of `tensorGemv_error_le` and `tensorGemm_error_le`. -/
theorem fma_mul_fmaSum_error_le (al be c : R)
    (hfin : ROps.IsFinite (ROps.fma be c (al * fmaSum a b 0 n)))
    (hn : GammaValid (unitRoundoff R) (n + 2)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let S := ∑ k ∈ Finset.range n, toReal (a k) * toReal (b k)
    let T := ∑ k ∈ Finset.range n, |toReal (a k) * toReal (b k)|
    |toReal (ROps.fma be c (al * fmaSum a b 0 n)) - (toReal al * S + toReal be * toReal c)|
      ≤ gamma u (n + 2) * (|toReal al| * T + |toReal be * toReal c|)
        + gemvUnderflow u η n |toReal al| :=
  fma_mul_fused_error_le_of_approx (Finset.abs_sum_le_sum_abs _ _)
    (fmaSum_zero_approx a b n (hn.mono unitRoundoff_nonneg (by omega))) hfin hn

/-- **The entry of the fresh products**: `α * fmaSum a b 0 n`, with `(n + 2) u < 1`:
`|fl(α Σ aₖ bₖ) - α Σ aₖ bₖ| ≤ γₙ₊₂ (|α| Σ |aₖ bₖ|) + gemvUnderflow u η n |α|`, the bound of
`tensorGemvNew_error_le` and `tensorGemmNew_error_le`. -/
theorem mul_fmaSum_error_le (al : R)
    (hfin : ROps.IsFinite (al * fmaSum a b 0 n))
    (hn : GammaValid (unitRoundoff R) (n + 2)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let S := ∑ k ∈ Finset.range n, toReal (a k) * toReal (b k)
    let T := ∑ k ∈ Finset.range n, |toReal (a k) * toReal (b k)|
    |toReal (al * fmaSum a b 0 n) - toReal al * S|
      ≤ gamma u (n + 2) * (|toReal al| * T) + gemvUnderflow u η n |toReal al| :=
  mul_fused_error_le_of_approx (Finset.abs_sum_le_sum_abs _ _)
    (fmaSum_zero_approx a b n (hn.mono unitRoundoff_nonneg (by omega))) hfin hn

end Entries

end NumLean.Rounding.Lemmas
