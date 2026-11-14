module

public import NumLean.Algebra.Normed
public import NumLean.Algebra.NormedLemmas
public import NumLean.Interfaces.Algebra.RCLike.Lawful
public import NumLean.Data.Prod.Algebra.NormedGroup
public import NumLean.Mathlib.Analysis.InnerProductSpace.ProdPi

@[expose] public section

namespace NumLean

/-- Products of lawful components, with NumLean's L2 `instRNormProd`
`rnorm x = √(rnorm x.1² + rnorm x.2²)`. -/
instance instLawfulRNormProd {X Y : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [RNorm X ℝ] [LawfulRNorm X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [RNorm Y ℝ] [LawfulRNorm Y] : LawfulRNorm (X × Y) where
  rnorm_add_le u v := by
    rw [rnorm_prod_def, rnorm_prod_def, rnorm_prod_def]
    change Real.sqrt _ ≤ Real.sqrt _ + Real.sqrt _
    simp only [← sq]
    exact Real.sqrt_sq_add_sq_le (LawfulRNorm.rnorm_nonneg _) (LawfulRNorm.rnorm_nonneg _)
      (LawfulRNorm.rnorm_nonneg _) (LawfulRNorm.rnorm_nonneg _) (LawfulRNorm.rnorm_nonneg _)
      (LawfulRNorm.rnorm_nonneg _) (LawfulRNorm.rnorm_add_le _ _) (LawfulRNorm.rnorm_add_le _ _)
  rnorm_smul c v := by
    rw [rnorm_prod_def, rnorm_prod_def, Prod.smul_fst, Prod.smul_snd, LawfulRNorm.rnorm_smul,
      LawfulRNorm.rnorm_smul]
    change Real.sqrt _ = |c| * Real.sqrt _
    rw [show |c| * RNorm.rnorm v.1 * (|c| * RNorm.rnorm v.1) + |c| * RNorm.rnorm v.2 *
        (|c| * RNorm.rnorm v.2) = (|c| * |c|) * (RNorm.rnorm v.1 * RNorm.rnorm v.1 +
        RNorm.rnorm v.2 * RNorm.rnorm v.2) by ring,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (abs_nonneg c)]
  continuous_rnorm := by
    have h : (RNorm.rnorm : X × Y → ℝ) = fun x => Real.sqrt
        (RNorm.rnorm x.1 * RNorm.rnorm x.1 + RNorm.rnorm x.2 * RNorm.rnorm x.2) :=
      funext fun x => rnorm_prod_def x
    have hX := LawfulRNorm.continuous_rnorm (X := X)
    have hY := LawfulRNorm.continuous_rnorm (X := Y)
    rw [h]
    exact Real.continuous_sqrt.comp
      (((hX.comp continuous_fst).mul (hX.comp continuous_fst)).add
        ((hY.comp continuous_snd).mul (hY.comp continuous_snd)))

/-- Products of components with an `AdjointSpace` inner product (so that `√` does not hide a
negative `re ⟪v, v⟫`), with the L2 `instRNormProd` and the sum `instInnerProd`. -/
instance instLawfulRNormInnerProd {𝕜 : Type} [RCLike 𝕜] {X Y : Type} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Inner 𝕜 X] [AdjointSpace 𝕜 X] [RNorm X ℝ] [LawfulRNormInner 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Inner 𝕜 Y] [AdjointSpace 𝕜 Y] [RNorm Y ℝ]
    [LawfulRNormInner 𝕜 Y] : LawfulRNormInner 𝕜 (X × Y) where
  rnorm_eq_norm₂ v := by
    rw [rnorm_prod_def]
    change Real.sqrt _ = Real.sqrt _
    rw [LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := 𝕜) v.1, LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := 𝕜) v.2,
      ← sq, ← sq, norm₂_sq_eq_re_inner, norm₂_sq_eq_re_inner]
    change _ = Real.sqrt (RCLike.re (inner 𝕜 v.1 v.1 + inner 𝕜 v.2 v.2))
    rw [map_add]

end NumLean
