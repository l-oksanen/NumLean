module

public import NumLean.Data.Scalars.Real.Algebra
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# Exact rounding instances at `ℝ` and `ℂ`

`ℝ` is the exact model: `toReal = id`, every value is finite, `machinePrec = 0` and
`minSubnormal = 0`, so `unitRoundoff ℝ = underflowBound ℝ = 0` and every error law has zero error.
`ℂ` is exact too, so the multiplication bounds hold with `gamma 0 2 = 0`.
-/

namespace NumLean

theorem unitRoundoff_real : unitRoundoff ℝ = 0 := by
  unfold unitRoundoff
  change (RCOps.machinePrec (R := ℝ) (K := ℝ)) / 2 = 0
  have : RCOps.machinePrec (R := ℝ) (K := ℝ) = 0 := rfl
  rw [this]; simp

theorem underflowBound_real : underflowBound ℝ = 0 := by
  unfold underflowBound
  change (ROps.minSubnormal (R := ℝ)) / 2 = 0
  have : ROps.minSubnormal (R := ℝ) = 0 := rfl
  rw [this]; simp

private theorem toReal_real (x : ℝ) : toReal x = x := rfl

noncomputable instance : LawfulRoundingROps ℝ where
  machinePrec_nonneg := by
    change 0 ≤ RCOps.machinePrec (R := ℝ) (K := ℝ)
    exact le_of_eq rfl
  minSubnormal_nonneg := le_of_eq rfl
  isFinite_add _ := ⟨rfl, rfl⟩
  isFinite_sub _ := ⟨rfl, rfl⟩
  isFinite_mul _ := ⟨rfl, rfl⟩
  add_error_le _ := by simp [unitRoundoff_real, toReal_real]
  sub_error_le _ := by simp [unitRoundoff_real, toReal_real]
  mul_error_le _ := by simp [unitRoundoff_real, underflowBound_real, toReal_real]
  div_error_le _ _ _ := by simp [unitRoundoff_real, underflowBound_real, toReal_real]
  isFinite_sqrt _ := rfl
  sqrt_error_le _ := by
    simp only [unitRoundoff_real, underflowBound_real, zero_mul, add_zero, toReal_real,
      abs_nonpos_iff]
    exact sub_eq_zero.mpr rfl
  toReal_zero := rfl
  zero_add_exact _ := by simp [toReal_real]
  isFinite_neg := rfl
  neg_exact _ := rfl
  isFinite_abs := rfl
  abs_exact _ := rfl
  le_iff_toReal_le _ _ := Iff.rfl
  lt_iff_toReal_lt _ _ := Iff.rfl
  isFinite_max _ _ := rfl
  max_exact _ _ := rfl
  isFinite_min _ _ := rfl
  min_exact _ _ := rfl
  isFinite_floor := rfl
  floor_exact _ := rfl
  isFinite_ceil := rfl
  ceil_exact _ := rfl
  isFinite_round := rfl
  round_exact _ := rfl
  sub_floor_exact _ _ := rfl
  floorInt_exact _ := rfl
  cellIndex_exact _ := Int.toNat_of_nonneg (le_max_left _ _)
  cellIndex_of_isNaN h := by cases h
  ofScientific_error_le _ := by
    simp only [unitRoundoff_real, underflowBound_real, zero_mul, add_zero, abs_nonpos_iff,
      sub_eq_zero]
    exact ofScientific_eq_scientificValue _ _ _
  isFinite_pi := rfl
  pi_error_le := by
    simp only [unitRoundoff_real, zero_mul, toReal_real, abs_nonpos_iff]
    exact sub_eq_zero.mpr rfl

noncomputable instance : ElementaryFnAccuracy ℝ where
  ulpBudget _ := 0
  ulpBudget₂ _ := 0
  ulpBudget_nonneg _ := le_rfl
  ulpBudget₂_nonneg _ := le_rfl
  error_le f _ _ := by
    intro _
    simp only [zero_mul, underflowBound_real, add_zero, abs_nonpos_iff, sub_eq_zero]
    cases f <;> rfl
  error_le₂ f _ _ _ := by
    intro _ _
    simp only [zero_mul, underflowBound_real, add_zero, abs_nonpos_iff, sub_eq_zero]
    cases f <;> rfl

private theorem gamma_zero_two : Rounding.gamma 0 2 = 0 := by simp [Rounding.gamma]

noncomputable instance : LawfulRoundingRCOps (R := ℝ) ℂ where
  re_zero := rfl
  im_zero := rfl
  re_make _ _ := rfl
  im_make _ _ := rfl
  re_add _ _ := rfl
  im_add _ _ := rfl
  re_sub _ _ := rfl
  im_sub _ _ := rfl
  re_neg _ := rfl
  im_neg _ := rfl
  re_star _ := rfl
  im_star _ := rfl
  isFinite_of_isFinite_re_mul _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  isFinite_of_isFinite_im_mul _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  re_mul_error_le z w _ := by
    simp only [unitRoundoff_real, underflowBound_real, gamma_zero_two, zero_mul, mul_zero,
      add_zero, abs_nonpos_iff, sub_eq_zero]
    exact Complex.mul_re z w
  im_mul_error_le z w _ := by
    simp only [unitRoundoff_real, underflowBound_real, gamma_zero_two, zero_mul, mul_zero,
      add_zero, abs_nonpos_iff, sub_eq_zero]
    exact Complex.mul_im z w

/-- `LawfulRoundingROps.isRoundingModel` at `ℝ` states the same hypothesis as the toolkit's exact
model `Rounding.IsRoundingModel.real`: `toReal` is the identity (`rfl`), `ROps.isFinite x = true` is
`True` (`isFinite _ := true`), and `u = η = 0` by `unitRoundoff_real`/`underflowBound_real`. -/
theorem isRoundingModel_real_eq :
    Rounding.IsRoundingModel (toReal : ℝ → ℝ) (fun x => ROps.isFinite x = true)
        (unitRoundoff ℝ) (underflowBound ℝ) =
      Rounding.IsRoundingModel (fun x : ℝ => x) (fun _ => True) 0 0 := by
  have h : (fun x : ℝ => ROps.isFinite x = true) = fun _ => True :=
    funext fun _ => eq_true rfl
  rw [unitRoundoff_real, underflowBound_real, h]
  rfl

/-- The model of `LawfulRoundingROps.isRoundingModel` at `ℝ`, transported to the exact model. -/
theorem isRoundingModel_real :
    Rounding.IsRoundingModel (fun x : ℝ => x) (fun _ => True) 0 0 :=
  isRoundingModel_real_eq ▸ LawfulRoundingROps.isRoundingModel (R := ℝ)

example : isRoundingModel_real = Rounding.IsRoundingModel.real := rfl

end NumLean
