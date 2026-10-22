module

public import NumLean.Data.Scalars.Real.Algebra
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# Exact rounding instances at `ℝ` and `ℂ`

`ℝ` is the exact model: `toReal = id`, every value is finite, `machinePrec = 0` and
`minSubnormal = 0`, so `unitRoundoff ℝ = underflowBound ℝ = 0` and every error law has zero error.
`LawfulRoundingROps ℝ` is the generic instance `LawfulROps.toLawfulRoundingROps`. `ℂ` is exact too, so the multiplication bounds hold with `gamma 0 2 = 0`.
-/

namespace NumLean

theorem unitRoundoff_real : unitRoundoff ℝ = 0 := LawfulROps.unitRoundoff_eq_zero

theorem underflowBound_real : underflowBound ℝ = 0 := LawfulROps.underflowBound_eq_zero

noncomputable instance : ElementaryFnAccuracy ℝ where
  ulpBudget _ := 0
  ulpBudget₂ _ := 0
  ulpBudget_nonneg _ := le_rfl
  ulpBudget₂_nonneg _ := le_rfl
  error_le f x _ _ := by
    simp [unitRoundoff_real, underflowBound_real, LawfulROps.toReal_eval]
  error_le₂ f x y _ _ _ := by
    simp [unitRoundoff_real, underflowBound_real, LawfulROps.toReal_eval₂]

private theorem gamma_zero_two : Rounding.gamma 0 2 = 0 := by simp [Rounding.gamma]

noncomputable instance : LawfulRoundingRCOps (R := ℝ) ℂ where
  isFinite_of_isFinite_re_mul _ _ _ := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  isFinite_of_isFinite_im_mul _ _ _ := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  re_mul_error_le z w _ := by
    simp only [unitRoundoff_real, underflowBound_real, gamma_zero_two, zero_mul, mul_zero,
      add_zero, abs_nonpos_iff, sub_eq_zero]
    exact Complex.mul_re z w
  im_mul_error_le z w _ := by
    simp only [unitRoundoff_real, underflowBound_real, gamma_zero_two, zero_mul, mul_zero,
      add_zero, abs_nonpos_iff, sub_eq_zero]
    exact Complex.mul_im z w

end NumLean
