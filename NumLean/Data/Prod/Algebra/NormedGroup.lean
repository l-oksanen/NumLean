module

public import NumLean.Interfaces.Algebra.NormedGroup.Lawful
public import NumLean.Interfaces.Algebra.RCLike.Basic
public import NumLean.Data.Prod.Algebra.Group
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

/-!
# Norm on a product

`rnorm` on `A × B` is the L2 combination `sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)` of the component norms, for
any real scalar `R` with `ROps R` (so `Float^[3] × Float^[2]` has a norm). `instRNormProd` is the
single place that writes it. The `Normed*Ops R (A × B)` instances have no fields: their `RNorm`
parent comes from `instRNormProd` and the algebra from the `Prod` instances of `Group.lean`.

Mathlib's `‖·‖` on `A × B` stays the max norm (design rule 5), so the two differ on products.
The Mathlib→Ops bridges (priority 50) applied to `Prod.normedAddCommGroup` give a max-norm
`NormedAddGroupOps ℝ (A × B)`. The default-priority instances below hide it from instance search;
it is still reachable as the term `instNormedAddGroupOpsOfNormedAddCommGroup (E := A × B)`.
-/

namespace NumLean

/- Component instances before `[ROps R]`: `R` is an `outParam` of `RNorm`, so it is fixed by the
components before the `ROps R` instance is searched. -/
instance instRNormProd {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] : RNorm (A × B) R where
  rnorm x :=
    let a := RNorm.rnorm x.1
    let b := RNorm.rnorm x.2
    ROps.sqrt (a * a + b * b)

theorem rnorm_prod_def {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] (x : A × B) :
    RNorm.rnorm x =
      ROps.sqrt (RNorm.rnorm x.1 * RNorm.rnorm x.1 + RNorm.rnorm x.2 * RNorm.rnorm x.2) := rfl

instance instNormedAddMonoidOpsProd {R A B : Type _} [NormedAddMonoidOps R A]
    [NormedAddMonoidOps R B] [ROps R] : NormedAddMonoidOps R (A × B) where

instance instNormedAddGroupOpsProd {R A B : Type _} [NormedAddGroupOps R A]
    [NormedAddGroupOps R B] [ROps R] : NormedAddGroupOps R (A × B) where

instance instNormedMonoidOpsProd {R A B : Type _} [NormedMonoidOps R A] [NormedMonoidOps R B]
    [ROps R] : NormedMonoidOps R (A × B) where

instance instNormedGroupOpsProd {R A B : Type _} [NormedGroupOps R A] [NormedGroupOps R B]
    [ROps R] : NormedGroupOps R (A × B) where

/-! ## Lawful data and laws

The product reads its norm through `R`'s own `requiv`, so `LawfulRNormOver R (A × B)` holds by
`rfl` and nested products compose. With components that read their norms through `R` as well
(`LawfulRNormOver R A`, `LawfulRNormOver R B`), `requiv (rnorm x)` is the Euclidean combination
of the component values (`requiv_rnorm_prod`), and the norm laws follow from those of the
components and Minkowski's inequality in `ℝ²` (`sqrt_sq_add_sq_le`). -/

instance instLawfulDataRNormProd {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R]
    [LawfulDataROps R] : LawfulDataRNorm (A × B) where
  requiv := LawfulDataRNorm.requiv (E := R)

instance instLawfulDataNormedAddMonoidOpsProd {R A B : Type _} [NormedAddMonoidOps R A]
    [NormedAddMonoidOps R B] [ROps R] [LawfulDataROps R] :
    LawfulDataNormedAddMonoidOps (A × B) where

instance instLawfulDataNormedAddGroupOpsProd {R A B : Type _} [NormedAddGroupOps R A]
    [NormedAddGroupOps R B] [ROps R] [LawfulDataROps R] :
    LawfulDataNormedAddGroupOps (A × B) where

instance instLawfulRNormOverProd {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R]
    [LawfulDataROps R] : LawfulRNormOver R (A × B) where
  requiv_eq _ := rfl

theorem requiv_rnorm_prod {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] [LawfulDataROps R]
    [LawfulROps R] [LawfulDataRNorm A] [LawfulRNormOver R A] [LawfulDataRNorm B]
    [LawfulRNormOver R B] (x : A × B) :
    LawfulDataRNorm.requiv (E := A × B) (RNorm.rnorm x) =
      Real.sqrt (LawfulDataRNorm.requiv (E := A) (RNorm.rnorm x.1) ^ 2 +
        LawfulDataRNorm.requiv (E := B) (RNorm.rnorm x.2) ^ 2) := by
  change LawfulDataRNorm.requiv (E := R) (ROps.sqrt _) = _
  rw [LawfulROps.sqrt_eq_ofReal]
  simp only [ROps.ofReal, ROps.toReal, Equiv.apply_symm_apply, LawfulROps.requiv_add,
    LawfulROps.requiv_mul, LawfulRNormOver.requiv_eq (R := R) (E := A),
    LawfulRNormOver.requiv_eq (R := R) (E := B), sq]

/-- Minkowski's inequality in `ℝ²`, with monotonicity: the L2 combination of two nonnegative
values below sums is below the sum of the L2 combinations. -/
theorem sqrt_sq_add_sq_le {a b a₁ a₂ b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hale : a ≤ a₁ + a₂) (hble : b ≤ b₁ + b₂) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  set s₁ := Real.sqrt (a₁ ^ 2 + b₁ ^ 2)
  set s₂ := Real.sqrt (a₂ ^ 2 + b₂ ^ 2)
  have hs₁ : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂ : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs₁sq : s₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hs₂sq : s₂ ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  -- Cauchy–Schwarz: `a₁ a₂ + b₁ b₂ ≤ s₁ s₂`
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ s₁ * s₂ := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (s₁ * s₂) ^ 2 := by
      rw [mul_pow, hs₁sq, hs₂sq]
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    exact (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hs₁ hs₂) two_ne_zero).1 hsq
  have ha' : a ^ 2 ≤ (a₁ + a₂) ^ 2 := pow_le_pow_left₀ ha hale 2
  have hb' : b ^ 2 ≤ (b₁ + b₂) ^ 2 := pow_le_pow_left₀ hb hble 2
  rw [Real.sqrt_le_iff]
  exact ⟨add_nonneg hs₁ hs₂, by nlinarith⟩

instance instLawfulNormedAddMonoidOpsProd {R A B : Type _} [NormedAddMonoidOps R A]
    [LawfulDataNormedAddMonoidOps A] [LawfulNormedAddMonoidOps A] [NormedAddMonoidOps R B]
    [LawfulDataNormedAddMonoidOps B] [LawfulNormedAddMonoidOps B] [ROps R] [LawfulDataROps R] :
    LawfulNormedAddMonoidOps (A × B) where

/- The component bounds come from the bridged normed groups, where `‖a‖ = requiv (rnorm a)` by
`rfl`. `LawfulRNormOver R A` needs `ROps R`, so it comes after the real scalar's instances. -/
open scoped Bridge in
instance instLawfulNormedAddGroupOpsProd {R A B : Type _} [NormedAddGroupOps R A]
    [LawfulDataNormedAddGroupOps A] [LawfulNormedAddGroupOps A] [NormedAddGroupOps R B]
    [LawfulDataNormedAddGroupOps B] [LawfulNormedAddGroupOps B] [ROps R] [LawfulDataROps R]
    [LawfulROps R] [LawfulRNormOver R A] [LawfulRNormOver R B] :
    LawfulNormedAddGroupOps (A × B) where
  toLawfulAddGroupOps := inferInstance
  rnorm_zero := by
    rw [requiv_rnorm_prod]
    change Real.sqrt (‖(0 : A)‖ ^ 2 + ‖(0 : B)‖ ^ 2) = 0
    simp
  rnorm_neg x := by
    rw [requiv_rnorm_prod, requiv_rnorm_prod]
    change Real.sqrt (‖-x.1‖ ^ 2 + ‖-x.2‖ ^ 2) = Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)
    rw [norm_neg, norm_neg]
  rnorm_add_le x y := by
    rw [requiv_rnorm_prod, requiv_rnorm_prod, requiv_rnorm_prod]
    change Real.sqrt (‖x.1 + y.1‖ ^ 2 + ‖x.2 + y.2‖ ^ 2) ≤
      Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) + Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    exact sqrt_sq_add_sq_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (norm_add_le _ _) (norm_add_le _ _)
  eq_zero_of_rnorm_eq_zero x h := by
    rw [requiv_rnorm_prod] at h
    change Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) = 0 at h
    rw [Real.sqrt_eq_zero (by positivity), add_eq_zero_iff_of_nonneg (by positivity)
      (by positivity), sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero] at h
    exact Prod.ext h.1 h.2

end NumLean
