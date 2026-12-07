/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Scalar
public import NumLean.Mathlib.Rounding.Gamma
public import NumLean.Mathlib.Rounding.Loop

/-!
# The invariants of a padded reduction

The reductions of the kernels (`NumLean/Kernel/Lib/Reduce.lean`, `Lib/Reduce/Chunk.lean`) add lane sums by a halving
tree whatever the number of entries: with few entries most lanes are empty, and the tree adds zeros. A computed
value goes through more additions than there are entries, so the bound `γ (N - 1)` of
`LawfulRoundingTensorRingOps.tensorSum_error_le` needs that adding a zero is exact (`AddZeroExact`,
`NumLean/Rounding/Scalar.lean`), and the count of entries of a subtree, not its depth, bounds the number of its
roundings. The invariants that carry this, real analysis, in the namespace `Reduce.Internal`:

* `SumBound u m s S T`: the invariant of a sum of `m` entries, computed `s`, exact `S`, with `T` the sum of the
  absolute values: `|s - S| ≤ γ (m - 1) T`, and all of them `0` when there is no entry;
* `DotBound u η m s S T`: the invariant of a fused sum of `m` products: `|s - S| ≤ γ m T + loopUnderflow u η m`;
* `AddClosed u P`: a family of invariants kept by an addition that errs by `u |s₁ + s₂|` and is exact when an
  operand is `0`;
* `SumBound.add`, `DotBound.add`: an addition keeps the invariant, with the counts added; `SumBound.zero`,
  `SumBound.leaf`, `DotBound.zero`: no entry, one entry; `SumBound.addClosed`, `DotBound.addClosed`: the two
  families are `AddClosed`.

The lanes, the tree and the launches keep them (`Ring/Internal/Reduce.lean`); the complex lane reductions reuse
`AddClosed` (`Complex/Internal/LanesBound.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Reduce.Internal

open NumLean.Rounding

/-- The invariant of a computed sum `s` of `m` entries with the exact sum `S` and the sum `T` of the absolute
values: `|s - S| ≤ γ (m - 1) T` (whenever `(m - 1) u < 1`), `|S| ≤ T`, and with no entry all three are `0`. -/
def SumBound (u : ℝ) (m : ℕ) (s S T : ℝ) : Prop :=
  (m = 0 → s = 0 ∧ S = 0 ∧ T = 0) ∧ |S| ≤ T ∧ (GammaValid u (m - 1) → |s - S| ≤ gamma u (m - 1) * T)

/-- The invariant of a computed fused sum `s` of `m` products with the exact sum `S` and the sum `T` of the
absolute values: `|s - S| ≤ γ m T + (1 + γ (m - 1)) m η` (whenever `m u < 1`), `|S| ≤ T`, and with no product all
three are `0`. -/
def DotBound (u η : ℝ) (m : ℕ) (s S T : ℝ) : Prop :=
  (m = 0 → s = 0 ∧ S = 0 ∧ T = 0) ∧ |S| ≤ T ∧ (GammaValid u m → |s - S| ≤ gamma u m * T + loopUnderflow u η m)

/-- A family of invariants `P m s S T` (a count, a computed value, its exact value, the sum of the absolute values)
that holds for nothing and is kept by an addition `s` of `s₁` and `s₂` that errs by `u |s₁ + s₂|` and is exact
when an operand is `0`: the counts, the exact values and the sums add. `SumBound u` and `DotBound u η` are such
families (`SumBound.addClosed`, `DotBound.addClosed`). -/
structure AddClosed (u : ℝ) (P : ℕ → ℝ → ℝ → ℝ → Prop) : Prop where
  /-- Nothing added. -/
  zero : P 0 0 0 0
  /-- An addition: the counts add. -/
  add : ∀ {m₁ m₂ : ℕ} {s₁ s₂ s S₁ S₂ T₁ T₂ : ℝ}, P m₁ s₁ S₁ T₁ → P m₂ s₂ S₂ T₂ →
    |s - (s₁ + s₂)| ≤ u * |s₁ + s₂| → (s₁ = 0 → s = s₂) → (s₂ = 0 → s = s₁) →
    P (m₁ + m₂) s (S₁ + S₂) (T₁ + T₂)

variable {u η : ℝ}

/-- No entry. -/
theorem SumBound.zero : SumBound u 0 0 0 0 :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, by simp, fun _ => by simp⟩

/-- One entry is itself. -/
theorem SumBound.leaf (x : ℝ) : SumBound u 1 x x |x| :=
  ⟨fun h => absurd h (by omega), le_refl _, fun _ => by simp⟩

/-- No product. -/
theorem DotBound.zero : DotBound u η 0 0 0 0 :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, by simp, fun _ => by simp [loopUnderflow]⟩

/-- **An addition keeps the invariant of a sum**: the counts add. With an operand without entries the addition
is exact; else the result went through one more rounding than the deeper operand, and `m₁ + m₂ - 1` is at least
that. -/
theorem SumBound.add (hu : 0 ≤ u) {m₁ m₂ : ℕ} {s₁ s₂ s S₁ S₂ T₁ T₂ : ℝ}
    (h₁ : SumBound u m₁ s₁ S₁ T₁) (h₂ : SumBound u m₂ s₂ S₂ T₂)
    (hs : |s - (s₁ + s₂)| ≤ u * |s₁ + s₂|) (hz₁ : s₁ = 0 → s = s₂) (hz₂ : s₂ = 0 → s = s₁) :
    SumBound u (m₁ + m₂) s (S₁ + S₂) (T₁ + T₂) := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · obtain ⟨rfl, rfl, rfl⟩ := h₁.1 rfl
    rw [hz₁ rfl]
    simpa using h₂
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · obtain ⟨rfl, rfl, rfl⟩ := h₂.1 rfl
    rw [hz₂ rfl]
    simpa using h₁
  refine ⟨fun h => absurd h (by omega), (abs_add_le _ _).trans (add_le_add h₁.2.1 h₂.2.1), fun hv => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, m₁ + m₂ - 1 = k + 1 := ⟨m₁ + m₂ - 2, by omega⟩
  rw [hk] at hv ⊢
  have hk' : GammaValid u k := hv.mono hu (Nat.le_succ k)
  have hT₁ : 0 ≤ T₁ := (abs_nonneg _).trans h₁.2.1
  have hT₂ : 0 ≤ T₂ := (abs_nonneg _).trans h₂.2.1
  have hγ := gamma_nonneg hu hk'
  have e₁ : |s₁ - S₁| ≤ gamma u k * T₁ :=
    (h₁.2.2 (hk'.mono hu (by omega))).trans
      (mul_le_mul_of_nonneg_right (gamma_mono hu (by omega) hk') hT₁)
  have e₂ : |s₂ - S₂| ≤ gamma u k * T₂ :=
    (h₂.2.2 (hk'.mono hu (by omega))).trans
      (mul_le_mul_of_nonneg_right (gamma_mono hu (by omega) hk') hT₂)
  have hab : |s₁ + s₂| ≤ (1 + gamma u k) * (T₁ + T₂) := by
    have h3 := abs_add_le (s₁ - S₁ + (s₂ - S₂)) (S₁ + S₂)
    have h4 := abs_add_le (s₁ - S₁) (s₂ - S₂)
    have h5 := abs_add_le S₁ S₂
    rw [show s₁ - S₁ + (s₂ - S₂) + (S₁ + S₂) = s₁ + s₂ by ring] at h3
    nlinarith [h₁.2.1, h₂.2.1]
  have hstep := gamma_succ hu hv
  calc |s - (S₁ + S₂)|
      ≤ |s - (s₁ + s₂)| + |s₁ - S₁| + |s₂ - S₂| := by
        have h3 := abs_add_le (s - (s₁ + s₂)) ((s₁ - S₁) + (s₂ - S₂))
        have h4 := abs_add_le (s₁ - S₁) (s₂ - S₂)
        rw [show s - (s₁ + s₂) + (s₁ - S₁ + (s₂ - S₂)) = s - (S₁ + S₂) by ring] at h3
        linarith
    _ ≤ u * ((1 + gamma u k) * (T₁ + T₂)) + gamma u k * T₁ + gamma u k * T₂ := by
        gcongr
        exact hs.trans (mul_le_mul_of_nonneg_left hab hu)
    _ = ((1 + gamma u k) * (1 + u) - 1) * (T₁ + T₂) := by ring
    _ ≤ gamma u (k + 1) * (T₁ + T₂) := mul_le_mul_of_nonneg_right hstep (add_nonneg hT₁ hT₂)

/-- **An addition keeps the invariant of a fused sum**: the counts add. A product went through its own rounding,
those of the later products of its lane and those of the additions above; with `m₁, m₂ ≥ 1` products on the two
sides that is at most `m₁ + m₂`. -/
theorem DotBound.add (hu : 0 ≤ u) (hη : 0 ≤ η) {m₁ m₂ : ℕ} {s₁ s₂ s S₁ S₂ T₁ T₂ : ℝ}
    (h₁ : DotBound u η m₁ s₁ S₁ T₁) (h₂ : DotBound u η m₂ s₂ S₂ T₂)
    (hs : |s - (s₁ + s₂)| ≤ u * |s₁ + s₂|) (hz₁ : s₁ = 0 → s = s₂) (hz₂ : s₂ = 0 → s = s₁) :
    DotBound u η (m₁ + m₂) s (S₁ + S₂) (T₁ + T₂) := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · obtain ⟨rfl, rfl, rfl⟩ := h₁.1 rfl
    rw [hz₁ rfl]
    simpa using h₂
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · obtain ⟨rfl, rfl, rfl⟩ := h₂.1 rfl
    rw [hz₂ rfl]
    simpa using h₁
  refine ⟨fun h => absurd h (by omega), (abs_add_le _ _).trans (add_le_add h₁.2.1 h₂.2.1), fun hv => ?_⟩
  have hT₁ : 0 ≤ T₁ := (abs_nonneg _).trans h₁.2.1
  have hT₂ : 0 ≤ T₂ := (abs_nonneg _).trans h₂.2.1
  -- one side: its bound, amplified by the addition, is within its share of the bound of the sum
  have side : ∀ {m : ℕ} {a A T : ℝ}, 0 < m → m + 1 ≤ m₁ + m₂ → 0 ≤ T → DotBound u η m a A T →
      |a - A| ≤ gamma u m * T + loopUnderflow u η m ∧
      u * T + (1 + u) * (gamma u m * T + loopUnderflow u η m)
        ≤ gamma u (m₁ + m₂) * T + (1 + gamma u (m₁ + m₂ - 1)) * m * η := by
    intro m a A T hm hle hT h
    have hvm1 : GammaValid u (m + 1) := hv.mono hu hle
    have hvm : GammaValid u m := hvm1.mono hu (Nat.le_succ m)
    have hvM : GammaValid u (m₁ + m₂ - 1) := hv.mono hu (Nat.sub_le _ _)
    refine ⟨h.2.2 hvm, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hvj : GammaValid u j := hvm.mono hu (Nat.le_succ j)
    have g1 := gamma_succ hu hvm1
    have g2 := gamma_succ hu hvm
    have g3 : gamma u (j + 1 + 1) ≤ gamma u (m₁ + m₂) := gamma_mono hu hle hv
    have g4 : gamma u (j + 1) ≤ gamma u (m₁ + m₂ - 1) := gamma_mono hu (by omega) hvM
    have hγj := gamma_nonneg hu hvj
    have hmη : 0 ≤ ((j + 1 : ℕ) : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη
    have c1 : u * T + (1 + u) * (gamma u (j + 1) * T) ≤ gamma u (m₁ + m₂) * T := by
      have : u * T + (1 + u) * (gamma u (j + 1) * T) = ((1 + gamma u (j + 1)) * (1 + u) - 1) * T := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (g1.trans g3) hT
    have c2 : (1 + u) * loopUnderflow u η (j + 1) ≤ (1 + gamma u (m₁ + m₂ - 1)) * ((j + 1 : ℕ) : ℝ) * η := by
      unfold loopUnderflow
      rw [Nat.add_sub_cancel]
      have e1 : (1 + u) * ((1 + gamma u j) * ((j + 1 : ℕ) : ℝ) * η)
          = ((1 + gamma u j) * (1 + u)) * (((j + 1 : ℕ) : ℝ) * η) := by ring
      have e2 : (1 + gamma u (m₁ + m₂ - 1)) * ((j + 1 : ℕ) : ℝ) * η
          = (1 + gamma u (m₁ + m₂ - 1)) * (((j + 1 : ℕ) : ℝ) * η) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith) hmη
    linarith
  obtain ⟨e₁, b₁⟩ := side hm₁ (by omega) hT₁ h₁
  obtain ⟨e₂, b₂⟩ := side hm₂ (by omega) hT₂ h₂
  have hab : |s₁ + s₂| ≤ T₁ + T₂ + (gamma u m₁ * T₁ + loopUnderflow u η m₁)
      + (gamma u m₂ * T₂ + loopUnderflow u η m₂) := by
    have h3 := abs_add_le (s₁ - S₁ + (s₂ - S₂)) (S₁ + S₂)
    have h4 := abs_add_le (s₁ - S₁) (s₂ - S₂)
    have h5 := abs_add_le S₁ S₂
    rw [show s₁ - S₁ + (s₂ - S₂) + (S₁ + S₂) = s₁ + s₂ by ring] at h3
    linarith [h₁.2.1, h₂.2.1]
  have h6 := abs_add_le (s - (s₁ + s₂)) ((s₁ - S₁) + (s₂ - S₂))
  have h7 := abs_add_le (s₁ - S₁) (s₂ - S₂)
  rw [show s - (s₁ + s₂) + (s₁ - S₁ + (s₂ - S₂)) = s - (S₁ + S₂) by ring] at h6
  have h8 := hs.trans (mul_le_mul_of_nonneg_left hab hu)
  unfold loopUnderflow at b₁ b₂ e₁ e₂ h8 ⊢
  push_cast
  linarith

/-- The invariants of a sum are kept by additions. -/
theorem SumBound.addClosed (hu : 0 ≤ u) : AddClosed u (SumBound u) :=
  ⟨SumBound.zero, fun h₁ h₂ hs hz₁ hz₂ => SumBound.add hu h₁ h₂ hs hz₁ hz₂⟩

/-- The invariants of a fused sum are kept by additions. -/
theorem DotBound.addClosed (hu : 0 ≤ u) (hη : 0 ≤ η) : AddClosed u (DotBound u η) :=
  ⟨DotBound.zero, fun h₁ h₂ hs hz₁ hz₂ => DotBound.add hu hη h₁ h₂ hs hz₁ hz₂⟩

end NumLean.KernelLang.Reduce.Internal
