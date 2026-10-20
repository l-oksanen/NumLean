module

public import NumLean.Data.Scalars.Real
public import NumLean.Interfaces.HasFlatRepr

@[expose] public section

/-!
`ℂ` as the complex scalar of the `ℝ` model (hierarchy cleanup A7), next to `RealModel.lean`.

`RCOps ℝ ℂ` is `instRCOpsRealComplex` (`Real/Algebra.lean`: `make = Complex.mk`, `re = Complex.re`,
…; downstream code relies on these). Instance search always takes it for `RCOps ?R ℂ` (it is tried
before the generic `instRCOpsOfRCLike`, and an answer of the same type is never revisited), so its
laws are stated here: with them `ℂ^[I]` gets the tensor norm, `NormedAddCommGroup`,
`CompleteSpace` and, with Mathlib's `RCLike ℂ`, `InnerProductSpace ℂ`
(`Data/Tensor/Algebra/Lawful.lean`). The norm data (`requiv`, `reHom`, `imHom`) and all laws not
mentioning the order, `make`, `algebraMap` or the complex functions are those of
`instRCOpsOfRCLike`.
-/

namespace NumLean

/-- Tensors of complex numbers use `Array ℂ`, the specification storage. -/
instance instHasDefaultFlatReprComplex : HasDefaultFlatRepr ℂ (Array ℂ) where

noncomputable instance instLawfulDataRCOpsRealComplex : LawfulDataRCOps (R := ℝ) ℂ :=
  { instLawfulDataRCOpsOfRCLike (K := ℂ) with }

noncomputable instance instLawfulRCOpsRealComplex : LawfulRCOps (R := ℝ) ℂ :=
  { instLawfulRCOpsOfRCLike (K := ℂ) with
    le_refl z := ⟨le_refl _, beq_self_eq_true _⟩
    le_trans z w u hzw hwu := by
      obtain ⟨h1, h2⟩ := hzw
      obtain ⟨h3, h4⟩ := hwu
      exact ⟨h1.trans h3, by rw [beq_iff_eq] at *; exact h2.trans h4⟩
    lt_iff_le_not_ge z w := by
      change (z.re < w.re ∧ (z.im == w.im) = true) ↔
        (z.re ≤ w.re ∧ (z.im == w.im) = true) ∧ ¬(w.re ≤ z.re ∧ (w.im == z.im) = true)
      simp only [beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1.le, h2⟩, fun h => absurd h.1 (not_le.mpr h1)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨lt_of_le_of_ne h1 fun h => h3 ⟨h.ge, h2.symm⟩, h2⟩
    le_antisymm z w hzw hwz := by
      obtain ⟨h1, h2⟩ := hzw
      obtain ⟨h3, -⟩ := hwz
      rw [beq_iff_eq] at h2
      exact Complex.ext (le_antisymm h1 h3) h2
    re_add_im z := Complex.eta z
    re_add_im_algebraMap z := Complex.re_add_im z
    ofReal_re _ := rfl
    ofReal_im _ := rfl
    ofReal_re_algebraMap r := Complex.ofReal_re r
    ofReal_im_algebraMap r := Complex.ofReal_im r
    le_iff_re_im {z w} := by
      change (z.re ≤ w.re ∧ (z.im == w.im) = true) ↔ z.re ≤ w.re ∧ z.im = w.im
      rw [beq_iff_eq]
    cexp_eq_ofComplex _ := rfl
    csin_eq_ofComplex _ := rfl
    ccos_eq_ofComplex _ := rfl
    cpow_eq_ofComplex _ _ := rfl
    clog_eq_ofComplex _ := rfl
    csqrt_eq_ofComplex _ := rfl
    ctan_eq_ofComplex _ := rfl
    csinh_eq_ofComplex _ := rfl
    ccosh_eq_ofComplex _ := rfl
    ctanh_eq_ofComplex _ := rfl
    cabs_eq _ := rfl
    carg_eq _ := rfl }

instance instLawfulRCOpsOverRealComplex : LawfulRCOpsOver ℝ ℂ where
  requiv_eq _ := rfl

end NumLean
