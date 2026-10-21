module

public import NumLean.Data.Scalars.Real.Rounding
public import NumLean.Mathlib.Rounding.SumTree

@[expose] public section

/-!
# Tests of the exact rounding instances at `ℝ` and `ℂ`
-/

namespace NumLean.Tests.Rounding

open NumLean

example : LawfulRoundingROps ℝ := inferInstance
noncomputable example : ElementaryFnAccuracy ℝ := inferInstance
example : LawfulRoundingRCOps (R := ℝ) ℂ := inferInstance

example : unitRoundoff ℝ = 0 := unitRoundoff_real
example : underflowBound ℝ = 0 := underflowBound_real

/-- The toolkit's summation bound at `ℝ` through `isRoundingModel`: every order of summation is
exact. -/
example {α : Type} (f : α → ℝ) (t : NumLean.Rounding.SumTree α) :
    |toReal (t.eval f) - t.sumLeaves (fun a => toReal (f a))| = 0 := by
  have hd : (t.depth : ℝ) * unitRoundoff ℝ < 1 := by
    rw [unitRoundoff_real]; simp
  have h := NumLean.Rounding.SumTree.eval_error_le (LawfulRoundingROps.isRoundingModel (R := ℝ))
    (f := f) t rfl hd
  rw [unitRoundoff_real] at h
  have h0 : NumLean.Rounding.gamma 0 t.depth = 0 := by simp [Rounding.gamma]
  rw [h0, zero_mul] at h
  exact le_antisymm h (abs_nonneg _)

end NumLean.Tests.Rounding
