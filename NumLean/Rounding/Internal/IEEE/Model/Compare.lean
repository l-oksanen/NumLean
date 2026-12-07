/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Model.Ops
@[expose] public section

/-!
# Comparisons

On canonical finite floats, `UnpackedFloat.compare` agrees with the order of the real values.

It serves `Rounding/Internal/IEEE/Binary.lean`, and through it `Rounding/Instances.lean`.
-/

namespace Float.Model.UnpackedFloat

variable {spec : Format}

/-- Lexicographic comparison of (exponent, mantissa) is the real comparison for canonical
positive floats. -/
private theorem compare_pos (m₁ m₂ : ℕ) (e₁ e₂ : ℤ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h₁ : IsCanonical spec (.finite .positive m₁ e₁ hm₁))
    (h₂ : IsCanonical spec (.finite .positive m₂ e₂ hm₂)) :
    (Ord.compare e₁ e₂).then (Ord.compare m₁ m₂) = Ord.compare ((m₁ : ℝ) * 2 ^ e₁) ((m₂ : ℝ) * 2 ^ e₂) := by
  have hp := Format.two_le_mantissaBits spec
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  -- `e₁ < e₂` forces a smaller value
  have key : ∀ (a b : ℕ) (ea eb : ℤ) (ha : 0 < a) (hb : 0 < b),
      IsCanonical spec (.finite .positive a ea ha) → IsCanonical spec (.finite .positive b eb hb) →
      ea < eb → (a : ℝ) * 2 ^ ea < (b : ℝ) * 2 ^ eb := by
    rintro a b ea eb ha hb ⟨hea, ham, -⟩ ⟨heb, -, hbl⟩ hlt
    have hbn : 2 ^ (spec.mantissaBits - 1) ≤ b := by
      rcases hbl with h | h
      · exact h
      · omega
    have hpow : (2 : ℝ) ^ (spec.mantissaBits : ℤ) = 2 * 2 ^ ((spec.mantissaBits - 1 : ℕ) : ℤ) := by
      rw [← zpow_one_add₀ h2]; congr 1; omega
    calc (a : ℝ) * 2 ^ ea < (2 : ℝ) ^ (spec.mantissaBits : ℤ) * 2 ^ ea := by
          gcongr; rw [zpow_natCast]; exact_mod_cast ham
      _ = (2 : ℝ) ^ ((spec.mantissaBits - 1 : ℕ) : ℤ) * 2 ^ (ea + 1) := by
          rw [hpow, zpow_add_one₀ h2]; ring
      _ ≤ (b : ℝ) * 2 ^ eb := by
          gcongr
          · rw [zpow_natCast]; exact_mod_cast hbn
          · norm_num
          · omega
  rcases lt_trichotomy e₁ e₂ with h | h | h
  · rw [(compare_lt_iff_lt).mpr h, (compare_lt_iff_lt).mpr (key _ _ _ _ _ _ h₁ h₂ h)]; rfl
  · subst h
    rw [compare_eq_iff_eq.mpr rfl]
    change Ord.compare m₁ m₂ = _
    rcases lt_trichotomy m₁ m₂ with h | h | h
    · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr]
      gcongr
    · subst h; rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
    · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr]
      gcongr
  · rw [(compare_gt_iff_gt).mpr h, (compare_gt_iff_gt).mpr (key _ _ _ _ _ _ h₂ h₁ h)]; rfl

theorem compare_eq_some_compare_toReal (x y : UnpackedFloat) (hx : IsCanonical spec x) (hy : IsCanonical spec y)
    (hnx : x.IsFinite) (hny : y.IsFinite) :
    UnpackedFloat.compare x y = some (Ord.compare (toReal x) (toReal y)) := by
  cases x <;> cases y <;> simp only [IsFinite, isFinite, Bool.false_eq_true] at hnx hny
  case zero.zero => simp [UnpackedFloat.compare, toReal]
  case zero.finite _ s m e hm =>
    have : (0 : ℝ) < m * 2 ^ e := by positivity
    cases s <;> simp [UnpackedFloat.compare, toReal, Sign.toReal] <;>
      first | exact (compare_gt_iff_gt.mpr (by linarith)).symm
            | exact (compare_lt_iff_lt.mpr this).symm
  case finite.zero s m e hm _ =>
    have : (0 : ℝ) < m * 2 ^ e := by positivity
    cases s <;> simp [UnpackedFloat.compare, toReal, Sign.toReal] <;>
      first | exact (compare_lt_iff_lt.mpr (by linarith)).symm
            | exact (compare_gt_iff_gt.mpr this).symm
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    have p1 : (0 : ℝ) < m₁ * 2 ^ e₁ := by positivity
    have p2 : (0 : ℝ) < m₂ * 2 ^ e₂ := by positivity
    have hc := compare_pos m₁ m₂ e₁ e₂ hm₁ hm₂ hx hy
    cases s₁ <;> cases s₂ <;> simp only [UnpackedFloat.compare, toReal, Sign.toReal, Option.some.injEq]
    · -- both negative
      have hc' := compare_pos m₂ m₁ e₂ e₁ hm₂ hm₁ hy hx
      rw [hc]
      rcases lt_trichotomy ((m₁ : ℝ) * 2 ^ e₁) ((m₂ : ℝ) * 2 ^ e₂) with h | h | h
      · rw [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr (by linarith)]; rfl
      · rw [compare_eq_iff_eq.mpr h, compare_eq_iff_eq.mpr (by linarith)]; rfl
      · rw [compare_gt_iff_gt.mpr h, compare_lt_iff_lt.mpr (by linarith)]; rfl
    · exact (compare_lt_iff_lt.mpr (by linarith)).symm
    · exact (compare_gt_iff_gt.mpr (by linarith)).symm
    · rw [hc]; congr 1 <;> ring

theorem le_iff_toReal_le (x y : UnpackedFloat) (hx : IsCanonical spec x) (hy : IsCanonical spec y)
    (hnx : x.IsFinite) (hny : y.IsFinite) : x.le y = true ↔ toReal x ≤ toReal y := by
  unfold UnpackedFloat.le
  rw [compare_eq_some_compare_toReal x y hx hy hnx hny]
  simp only [Option.any_some, Ordering.isLE_iff_ne_gt, compare_gt_iff_gt, not_lt]

theorem lt_iff_toReal_lt (x y : UnpackedFloat) (hx : IsCanonical spec x) (hy : IsCanonical spec y)
    (hnx : x.IsFinite) (hny : y.IsFinite) : x.lt y = true ↔ toReal x < toReal y := by
  unfold UnpackedFloat.lt
  rw [compare_eq_some_compare_toReal x y hx hy hnx hny]
  simp only [beq_iff_eq, Option.some.injEq, compare_lt_iff_lt]

end Float.Model.UnpackedFloat
