module

public import NumLean.Data.Scalars.Real.Algebra
public import NumLean.Data.Scalars.Real.HasFlatRepr
public import NumLean.Interfaces.HasFlatRepr

@[expose] public section

/-!
`ℂ` as the complex scalar of the `ℝ` model, next to `RealModel.lean`.

`RCOps ℝ ℂ` is `instRCOpsRealComplex` (`Real/Algebra.lean`: `make = Complex.mk`, `re = Complex.re`,
…; downstream code relies on these). Instance search always takes it for `RCOps ?R ℂ` (it is tried
before the generic `instRCOpsOfRCLike`, and an answer of the same type is never revisited), so its
laws are stated here: with them `ℂ^[I]` gets the tensor norm, `NormedAddCommGroup`,
`CompleteSpace` and, with Mathlib's `RCLike ℂ`, `InnerProductSpace ℂ`
(`Data/Tensor/Algebra/Lawful.lean`). The map `toReal` and all laws not
mentioning the order, `make`, `algebraMap` or the complex functions are those of
`instRCOpsOfRCLike`.
-/

namespace NumLean

/-- On `ℂ` over `ℝ`, `toComplex` is the identity. -/
@[simp] theorem RCOps.toComplex_eq_self (z : ℂ) : RCOps.toComplex z = z := rfl

/-- On `ℂ` over `ℝ`, `ofComplex` is the identity (`make` is `Complex.mk`, so this is eta). -/
@[simp] theorem RCOps.ofComplex_eq_self (z : ℂ) : (RCOps.ofComplex z : ℂ) = z := rfl

noncomputable instance instLawfulRCOpsRealComplex : LawfulRCOps (R := ℝ) ℂ :=
  { instLawfulRCOpsOfRCLike (K := ℂ) with
    le_refl z := ⟨le_refl _, rfl⟩
    le_trans z w u hzw hwu := ⟨hzw.1.trans hwu.1, hzw.2.trans hwu.2⟩
    lt_iff_le_not_ge z w := by
      change (z.re < w.re ∧ z.im = w.im) ↔
        (z.re ≤ w.re ∧ z.im = w.im) ∧ ¬(w.re ≤ z.re ∧ w.im = z.im)
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1.le, h2⟩, fun h => absurd h.1 (not_le.mpr h1)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨lt_of_le_of_ne h1 fun h => h3 ⟨h.ge, h2.symm⟩, h2⟩
    le_antisymm z w hzw hwz := Complex.ext (le_antisymm hzw.1 hwz.1) hzw.2
    re_add_im_algebraMap z := Complex.re_add_im z
    re_zero := rfl
    re_add _ _ := rfl
    im_zero := rfl
    im_add _ _ := rfl
    ofReal_re_algebraMap _ := rfl
    ofReal_im_algebraMap _ := rfl
    conj_re _ := rfl
    le_iff_re_im := Iff.rfl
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

end NumLean
