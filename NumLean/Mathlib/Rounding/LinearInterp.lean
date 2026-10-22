module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Real piecewise-linear interpolation

Pure-`ℝ` toolkit for the 1-D linear interpolation algorithm: nodes `f : Fin (n + 1) → ℝ` at
unit spacing and a coordinate `s ∈ [0, n]`.

* `realCellIndex s n` is `⌊s⌋` clamped to `[0, n]` (`realCellIndex_eq_floor`), the real image of
  the cell index law `ROps.cellIndex_eq`; `nextNode k = min (k + 1) n`.
* `realLinearInterp f s = f k + (s - k) (f (nextNode k) - f k)` with `k = realCellIndex s n`, the
  continuous piecewise-linear interpolant (`realLinearInterp_natCast`, and
  `realLinearInterp_eq_of_mem_cell` on each closed cell).
* `abs_realLinearInterp_sub_le`: with consecutive differences at most `L`, the interpolant is
  `L`-Lipschitz on `[0, n]`, so a cell flip near a node costs only `L |s - σ|`.
* `abs_realLinearInterp_le_of_le`: the bound `M + L` of the two terms, used by the float bound.
-/

namespace NumLean.Rounding

/-- The next node `min (k + 1) n`; the last node is its own successor. -/
def nextNode {n : ℕ} (k : Fin (n + 1)) : Fin (n + 1) := ⟨min (k + 1) n, by omega⟩

/-- The cell of `s`: `⌊s⌋` clamped to `[0, n]`, the real image of the law
`ROps.cellIndex_eq`. -/
noncomputable def realCellIndex (s : ℝ) (n : ℕ) : Fin (n + 1) :=
  ⟨(max 0 (min ⌊s⌋ (n : ℤ))).toNat, by omega⟩

/-- The linear interpolant of the nodes `(j, f j)` at `s`. On `[0, n]` it is the continuous
piecewise-linear interpolant; at `s = n`, `k = nextNode k = n`. -/
noncomputable def realLinearInterp {n : ℕ} (f : Fin (n + 1) → ℝ) (s : ℝ) : ℝ :=
  let k := realCellIndex s n
  f k + (s - k) * (f (nextNode k) - f k)

variable {n : ℕ}

/-- On `[0, n]` the cell index is `⌊s⌋`. -/
theorem realCellIndex_eq_floor {s : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    ((realCellIndex s n : ℕ) : ℤ) = ⌊s⌋ := by
  have h0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.mpr hs
  have h1 : ⌊s⌋ ≤ n := by simpa using Int.floor_mono hsn
  simp only [realCellIndex]
  omega

/-- `realCellIndex_eq_floor` cast to `ℝ`. -/
theorem realCellIndex_cast_eq_floor {s : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    ((realCellIndex s n : ℕ) : ℝ) = ⌊s⌋ := by
  rw [← realCellIndex_eq_floor hs hsn]; rfl

/-- The cell index of `s ∈ [0, n]` is at most `s`. -/
theorem realCellIndex_le {s : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    ((realCellIndex s n : ℕ) : ℝ) ≤ s := by
  rw [realCellIndex_cast_eq_floor hs hsn]; exact Int.floor_le s

/-- The fractional part `s - k` of `s ∈ [0, n]` is at most `1`. -/
theorem sub_realCellIndex_le_one {s : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    s - ((realCellIndex s n : ℕ) : ℝ) ≤ 1 := by
  rw [realCellIndex_cast_eq_floor hs hsn]; linarith [Int.lt_floor_add_one s]

/-- The cell index of a node is the node. -/
theorem realCellIndex_natCast (j : Fin (n + 1)) : realCellIndex ((j : ℕ) : ℝ) n = j := by
  apply Fin.ext
  have := realCellIndex_eq_floor (s := ((j : ℕ) : ℝ)) (n := n) (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.lt_succ_iff.mp j.2)
  rw [Int.floor_natCast] at this
  exact_mod_cast this

/-- The interpolant takes the node values at the nodes. -/
theorem realLinearInterp_natCast (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    realLinearInterp f ((j : ℕ) : ℝ) = f j := by
  simp [realLinearInterp, realCellIndex_natCast]

/-- On the cell `[j, j + 1]` the interpolant is the line through `f j` and `f (j + 1)`. -/
theorem realLinearInterp_eq_of_mem_cell (f : Fin (n + 1) → ℝ) (j : Fin n) {s : ℝ}
    (h1 : ((j : ℕ) : ℝ) ≤ s) (h2 : s ≤ (j : ℕ) + 1) :
    realLinearInterp f s =
      f j.castSucc + (s - (j : ℕ)) * (f j.succ - f j.castSucc) := by
  have hs : 0 ≤ s := le_trans (Nat.cast_nonneg _) h1
  have hsn : s ≤ n := h2.trans (by exact_mod_cast j.2)
  rcases h2.lt_or_eq with h2 | h2
  · have hk : realCellIndex s n = j.castSucc := by
      apply Fin.ext
      have := realCellIndex_eq_floor hs hsn
      rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩] at this
      simpa using this
    have hnext : nextNode j.castSucc = j.succ := by
      apply Fin.ext; simp [nextNode]
    simp [realLinearInterp, hk, hnext]
  · subst h2
    have := realLinearInterp_natCast f j.succ
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at this
    rw [this]; ring

/-- The Lipschitz bound for `0 ≤ σ ≤ s ≤ k ≤ n`, by induction on `k`: cells are chained through
the nodes, where the interpolant is continuous. -/
private theorem abs_realLinearInterp_sub_le_of_le_nat (f : Fin (n + 1) → ℝ) {L : ℝ}
    (hL : ∀ j : Fin n, |f j.succ - f j.castSucc| ≤ L) :
    ∀ k : ℕ, k ≤ n → ∀ σ s : ℝ, 0 ≤ σ → σ ≤ s → s ≤ k →
      |realLinearInterp f s - realLinearInterp f σ| ≤ L * (s - σ) := by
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
    have hcell : ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 →
        realLinearInterp f t = f j.castSucc + (t - k) * (f j.succ - f j.castSucc) :=
      fun t h1 h2 => realLinearInterp_eq_of_mem_cell f j h1 h2
    push_cast at hs
    by_cases hσk : (k : ℝ) ≤ σ
    · rw [hcell s (by linarith) hs, hcell σ hσk (by linarith)]
      calc |f j.castSucc + (s - k) * (f j.succ - f j.castSucc) -
              (f j.castSucc + (σ - k) * (f j.succ - f j.castSucc))|
          = (s - σ) * |f j.succ - f j.castSucc| := by
            rw [show f j.castSucc + (s - k) * (f j.succ - f j.castSucc) -
                (f j.castSucc + (σ - k) * (f j.succ - f j.castSucc)) =
                (s - σ) * (f j.succ - f j.castSucc) by ring, abs_mul,
              abs_of_nonneg (by linarith)]
        _ ≤ (s - σ) * L := mul_le_mul_of_nonneg_left (hL j) (by linarith)
        _ = L * (s - σ) := mul_comm _ _
    · rw [not_le] at hsk hσk
      have h1 := ih (by omega) σ k hσ hσk.le le_rfl
      have h2 : |realLinearInterp f s - realLinearInterp f k| ≤ L * (s - k) := by
        rw [hcell s hsk.le hs, hcell k le_rfl (by linarith)]
        calc |f j.castSucc + (s - k) * (f j.succ - f j.castSucc) -
                (f j.castSucc + (k - k) * (f j.succ - f j.castSucc))|
            = (s - k) * |f j.succ - f j.castSucc| := by
              rw [show f j.castSucc + (s - k) * (f j.succ - f j.castSucc) -
                  (f j.castSucc + (k - k) * (f j.succ - f j.castSucc)) =
                  (s - k) * (f j.succ - f j.castSucc) by ring, abs_mul,
                abs_of_nonneg (by linarith)]
          _ ≤ (s - k) * L := mul_le_mul_of_nonneg_left (hL j) (by linarith)
          _ = L * (s - k) := mul_comm _ _
      calc |realLinearInterp f s - realLinearInterp f σ|
          ≤ |realLinearInterp f s - realLinearInterp f k| +
              |realLinearInterp f k - realLinearInterp f σ| := abs_sub_le _ _ _
        _ ≤ L * (s - k) + L * (k - σ) := add_le_add h2 h1
        _ = L * (s - σ) := by ring

/-- **Cell flip.** If consecutive node values differ by at most `L`, the interpolant is
`L`-Lipschitz on `[0, n]`: moving `s` across a node, into another cell, costs only `L |s - σ|`. -/
theorem abs_realLinearInterp_sub_le (f : Fin (n + 1) → ℝ) {L s σ : ℝ}
    (hL : ∀ j : Fin n, |f j.succ - f j.castSucc| ≤ L) (hs : 0 ≤ s) (hsn : s ≤ n)
    (hσ : 0 ≤ σ) (hσn : σ ≤ n) :
    |realLinearInterp f s - realLinearInterp f σ| ≤ L * |s - σ| := by
  rcases le_total σ s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_realLinearInterp_sub_le_of_le_nat f hL n le_rfl σ s hσ h hsn
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_realLinearInterp_sub_le_of_le_nat f hL n le_rfl s σ hs h hσn

/-- The size of the two terms of the interpolant on `[0, n]`: `|f k| + (s - k) |f (k + 1) - f k|
≤ M + L` for `|f j| ≤ M`, consecutive differences at most `L` and `0 ≤ L` (needed for `n = 0`,
where `k` is the last node). -/
theorem abs_realLinearInterp_le_of_le (f : Fin (n + 1) → ℝ) {L M s : ℝ}
    (hL : ∀ j : Fin n, |f j.succ - f j.castSucc| ≤ L) (hL0 : 0 ≤ L) (hM : ∀ j, |f j| ≤ M)
    (hs : 0 ≤ s) (hsn : s ≤ n) :
    |f (realCellIndex s n)| + (s - (realCellIndex s n : ℕ)) *
        |f (nextNode (realCellIndex s n)) - f (realCellIndex s n)| ≤ M + L := by
  set k := realCellIndex s n with hk
  have h0 : 0 ≤ s - (k : ℕ) := sub_nonneg.mpr (realCellIndex_le hs hsn)
  have h1 : s - (k : ℕ) ≤ 1 := sub_realCellIndex_le_one hs hsn
  have hd : |f (nextNode k) - f k| ≤ L := by
    by_cases hkn : (k : ℕ) < n
    · have hnext : nextNode k = (⟨k, hkn⟩ : Fin n).succ := by
        apply Fin.ext; simp [nextNode]; omega
      have hcs : k = (⟨k, hkn⟩ : Fin n).castSucc := rfl
      rw [hnext]; nth_rewrite 2 [hcs]; exact hL _
    · have hnext : nextNode k = k := by
        apply Fin.ext; simp [nextNode]; omega
      simpa [hnext] using hL0
  have := mul_le_mul h1 hd (abs_nonneg _) zero_le_one
  nlinarith [hM k, mul_le_mul_of_nonneg_left hd h0]

end NumLean.Rounding
