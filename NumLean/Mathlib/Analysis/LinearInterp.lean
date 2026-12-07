/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
@[expose] public section

/-!
# Real piecewise-linear interpolation

Pure-`ℝ` toolkit for the 1-D linear interpolation algorithm: nodes `f : Fin (n + 1) → ℝ` at
unit spacing and a coordinate `s ∈ [0, n]`.

* The cell of `s` is `Fin.clamp ⌊s⌋₊ n`, the real image of the cell index law
  `LawfulRoundingROps.cellIndex_eq_clamp_floor`; the next node of `k` is `Fin.clamp (k + 1) n`. On
  `[0, n]` the cell index is `⌊s⌋₊` (`Real.val_clamp_floor`).
* `Real.linearInterp f s = f k + (s - k) (f (k + 1) - f k)` with `k = Fin.clamp ⌊s⌋₊ n` (and the
  last node its own successor) is the continuous piecewise-linear interpolant
  (`Real.linearInterp_natCast`, and `Real.linearInterp_eq_of_mem_cell` on each closed cell).
* `Real.abs_linearInterp_sub_le_of_mem_cell`: within one cell `[j, j + 1]` the interpolant is
  `L`-Lipschitz when the slope `f (j + 1) - f j` is at most `L` in magnitude.
* `Real.linearInterp_lipschitzOnWith`: with consecutive differences at most `L`, the interpolant is
  `L`-Lipschitz on `[0, n]`, so a cell flip near a node costs only `L |s - σ|`.
* `Real.abs_linearInterp_le_of_le`: the bound `M + L` of the two terms, used by the float bound.
-/

namespace Real

variable {n : ℕ}

/-- The linear interpolant of the nodes `(j, f j)` at `s`. On `[0, n]` it is the continuous
piecewise-linear interpolant; at `s = n`, `k = Fin.clamp (k + 1) n = n`. -/
noncomputable def linearInterp {n : ℕ} (f : Fin (n + 1) → ℝ) (s : ℝ) : ℝ :=
  let k := Fin.clamp ⌊s⌋₊ n
  f k + (s - k) * (f (Fin.clamp (k + 1) n) - f k)

/-- On `[0, n]` the cell index is `⌊s⌋₊`. -/
theorem val_clamp_floor {s : ℝ} (hsn : s ≤ n) : (Fin.clamp ⌊s⌋₊ n : ℕ) = ⌊s⌋₊ :=
  min_eq_left (Nat.floor_le_of_le hsn)

/-- The cell index of `s ∈ [0, n]` is at most `s`. -/
theorem val_clamp_floor_le {s : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    ((Fin.clamp ⌊s⌋₊ n : ℕ) : ℝ) ≤ s := by
  rw [val_clamp_floor hsn]; exact Nat.floor_le hs

/-- The fractional part `s - k` of `s ∈ [0, n]` is at most `1`. -/
theorem sub_val_clamp_floor_le_one {s : ℝ} (hsn : s ≤ n) :
    s - ((Fin.clamp ⌊s⌋₊ n : ℕ) : ℝ) ≤ 1 := by
  rw [val_clamp_floor hsn]; linarith [Nat.lt_floor_add_one s]

/-- The cell index of a node is the node. -/
theorem clamp_floor_natCast (j : Fin (n + 1)) : Fin.clamp ⌊((j : ℕ) : ℝ)⌋₊ n = j := by
  apply Fin.ext
  rw [val_clamp_floor (by exact_mod_cast Nat.lt_succ_iff.mp j.2), Nat.floor_natCast]

/-- The interpolant takes the node values at the nodes. -/
theorem linearInterp_natCast (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    linearInterp f ((j : ℕ) : ℝ) = f j := by
  dsimp only [linearInterp]
  rw [clamp_floor_natCast]
  simp

/-- On the cell `[j, j + 1]` the interpolant is the line through `f j` and `f (j + 1)`. -/
theorem linearInterp_eq_of_mem_cell (f : Fin (n + 1) → ℝ) (j : Fin n) {s : ℝ}
    (h1 : ((j : ℕ) : ℝ) ≤ s) (h2 : s ≤ (j : ℕ) + 1) :
    linearInterp f s =
      f j.castSucc + (s - (j : ℕ)) * (f j.succ - f j.castSucc) := by
  have hs : 0 ≤ s := le_trans (Nat.cast_nonneg _) h1
  have hsn : s ≤ n := h2.trans (by exact_mod_cast j.2)
  rcases h2.lt_or_eq with h2 | h2
  · have hk : Fin.clamp ⌊s⌋₊ n = j.castSucc := by
      apply Fin.ext
      rw [val_clamp_floor hsn, Nat.floor_eq_iff hs]
      exact ⟨h1, h2⟩
    have hnext : Fin.clamp (((j.castSucc : Fin (n + 1)) : ℕ) + 1) n = j.succ := by
      apply Fin.ext; simp [Fin.clamp]
    dsimp only [linearInterp]
    rw [hk, hnext]
    simp
  · subst h2
    have := linearInterp_natCast f j.succ
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at this
    rw [this]; ring

/-- Within one cell `[j, j + 1]` the interpolant is `L`-Lipschitz when the slope
`f (j + 1) - f j` is at most `L` in magnitude. -/
theorem abs_linearInterp_sub_le_of_mem_cell (f : Fin (n + 1) → ℝ) {L : ℝ} (j : Fin n)
    (hL : |f j.succ - f j.castSucc| ≤ L) {σ s : ℝ} (h1 : ((j : ℕ) : ℝ) ≤ σ) (hσs : σ ≤ s)
    (h2 : s ≤ (j : ℕ) + 1) : |linearInterp f s - linearInterp f σ| ≤ L * (s - σ) := by
  rw [linearInterp_eq_of_mem_cell f j (h1.trans hσs) h2,
    linearInterp_eq_of_mem_cell f j h1 (hσs.trans h2)]
  calc |f j.castSucc + (s - (j : ℕ)) * (f j.succ - f j.castSucc) -
          (f j.castSucc + (σ - (j : ℕ)) * (f j.succ - f j.castSucc))|
      = (s - σ) * |f j.succ - f j.castSucc| := by
        rw [show f j.castSucc + (s - (j : ℕ)) * (f j.succ - f j.castSucc) -
            (f j.castSucc + (σ - (j : ℕ)) * (f j.succ - f j.castSucc)) =
            (s - σ) * (f j.succ - f j.castSucc) by ring, abs_mul,
          abs_of_nonneg (by linarith)]
    _ ≤ (s - σ) * L := mul_le_mul_of_nonneg_left hL (by linarith)
    _ = L * (s - σ) := mul_comm _ _

/-- The Lipschitz bound for `0 ≤ σ ≤ s ≤ k ≤ n`, by induction on `k`: cells are chained through
the nodes, where the interpolant is continuous. -/
private theorem abs_linearInterp_sub_le_of_le_nat (f : Fin (n + 1) → ℝ) {L : ℝ}
    (hL : ∀ j : Fin n, |f j.succ - f j.castSucc| ≤ L) :
    ∀ k : ℕ, k ≤ n → ∀ σ s : ℝ, 0 ≤ σ → σ ≤ s → s ≤ k →
      |linearInterp f s - linearInterp f σ| ≤ L * (s - σ) := by
  intro k
  induction k with
  | zero =>
    intro _ σ s hσ hσs hs
    have : s = σ := by push_cast at hs; linarith
    simp [this]
  | succ k ih =>
    intro hk σ s hσ hσs hs
    by_cases hsk : s ≤ k
    · exact ih (by omega) σ s hσ hσs hsk
    let j : Fin n := ⟨k, by omega⟩
    push_cast at hs
    by_cases hσk : (k : ℝ) ≤ σ
    · exact abs_linearInterp_sub_le_of_mem_cell f j (hL j) hσk hσs hs
    · rw [not_le] at hsk hσk
      have h1 := ih (by omega) σ k hσ hσk.le le_rfl
      have h2 : |linearInterp f s - linearInterp f k| ≤ L * (s - k) :=
        abs_linearInterp_sub_le_of_mem_cell f j (hL j) le_rfl hsk.le hs
      calc |linearInterp f s - linearInterp f σ|
          ≤ |linearInterp f s - linearInterp f k| +
              |linearInterp f k - linearInterp f σ| := abs_sub_le _ _ _
        _ ≤ L * (s - k) + L * (k - σ) := add_le_add h2 h1
        _ = L * (s - σ) := by ring

/-- **Cell flip.** If consecutive node values differ by at most `L`, the interpolant is
`L`-Lipschitz on `[0, n]`: moving `s` across a node, into another cell, costs only `L |s - σ|`. -/
theorem linearInterp_lipschitzOnWith (f : Fin (n + 1) → ℝ) {L : NNReal}
    (hL : ∀ j : Fin n, |f j.succ - f j.castSucc| ≤ L) :
    LipschitzOnWith L (linearInterp f) (Set.Icc 0 n) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs σ hσ => ?_
  simp only [Real.dist_eq]
  rcases le_total σ s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_linearInterp_sub_le_of_le_nat f hL n le_rfl σ s hσ.1 h hs.2
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_linearInterp_sub_le_of_le_nat f hL n le_rfl s σ hs.1 h hσ.2

/-- The size of the two terms of the interpolant on `[0, n]`: `|f k| + (s - k) |f (k + 1) - f k|
≤ M + L` for `|f j| ≤ M`, consecutive differences at most `L` and `0 ≤ L` (needed for `n = 0`,
where `k` is the last node). -/
theorem abs_linearInterp_le_of_le (f : Fin (n + 1) → ℝ) {L M s : ℝ}
    (hL : ∀ j : Fin n, |f j.succ - f j.castSucc| ≤ L) (hL0 : 0 ≤ L) (hM : ∀ j, |f j| ≤ M)
    (hs : 0 ≤ s) (hsn : s ≤ n) :
    let k := Fin.clamp ⌊s⌋₊ n
    |f k| + (s - (k : ℕ)) * |f (Fin.clamp ((k : ℕ) + 1) n) - f k| ≤ M + L := by
  intro k
  have h0 : 0 ≤ s - (k : ℕ) := sub_nonneg.mpr (val_clamp_floor_le hs hsn)
  have h1 : s - (k : ℕ) ≤ 1 := sub_val_clamp_floor_le_one hsn
  have hd : |f (Fin.clamp ((k : ℕ) + 1) n) - f k| ≤ L := by
    by_cases hkn : (k : ℕ) < n
    · have hnext : Fin.clamp ((k : ℕ) + 1) n = (⟨k, hkn⟩ : Fin n).succ := by
        apply Fin.ext; simp [Fin.clamp]; omega
      have hcs : k = (⟨k, hkn⟩ : Fin n).castSucc := rfl
      rw [hnext]; nth_rewrite 2 [hcs]; exact hL _
    · have hnext : Fin.clamp ((k : ℕ) + 1) n = k := by
        apply Fin.ext; simp [Fin.clamp]; omega
      simpa [hnext] using hL0
  have := mul_le_mul h1 hd (abs_nonneg _) zero_le_one
  nlinarith [hM k, mul_le_mul_of_nonneg_left hd h0]

end Real
