module

public import NumLean.Algebra.Bridge.Normed
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ROps
public import NumLean.Data.Prod.Algebra.Group
public import NumLean.Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Group.Constructions
public import NumLean.Scalar.ROpsLemmas

@[expose] public section

/-!
# Norm on a product

`rnorm` on `A × B` is the L2 combination `sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)` of the component norms, for
any real scalar `R` with `ROps R` (so `Float64^[3] × Float64^[2]` has a norm). `instRNormProd` is the
single place that writes it. The `NormedAddMonoidOps R (A × B)` and `NormedAddGroupOps R (A × B)`
instances have no fields: their `RNorm` parent comes from `instRNormProd` and the algebra from the
`Prod` instances of `Group.lean`. `LawfulNormedAddGroupOps (A × B)` holds the four norm laws once;
the ring tier (`NormedRing.lean`) extends it and adds only `rnorm_mul_le`.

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

/-! ## Laws

The norm of `A`, `B` and `A × B` is read through the one `toReal` of `R`, so nested products
compose. With lawful components, `toReal (rnorm x)` is the Euclidean combination of the component
values (`toReal_rnorm_prod`), and the norm laws follow from those of the components and Minkowski's
inequality in `ℝ²` (`Real.sqrt_sq_add_sq_le`). -/

theorem toReal_rnorm_prod {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] [ToReal R]
    [LawfulROps R] (x : A × B) :
    toReal (RNorm.rnorm x) =
      Real.sqrt (toReal (RNorm.rnorm x.1) ^ 2 + toReal (RNorm.rnorm x.2) ^ 2) := by
  change toReal (ROps.sqrt _) = _
  rw [LawfulROps.toReal_sqrt, LawfulRCOps.toReal_add (K := R), LawfulROps.toReal_mul,
    LawfulROps.toReal_mul, sq, sq]

/- The component bounds come from the bridged normed groups, where `‖a‖ = toReal (rnorm a)` by
`rfl`. -/
open scoped Bridge in
instance instLawfulNormedAddGroupOpsProd {R A B : Type _} [RNorm A R] [AddGroupOps A]
    [RNorm B R] [AddGroupOps B] [ROps R] [ToReal R] [LawfulROps R] [LawfulNormedAddGroupOps A]
    [LawfulNormedAddGroupOps B] :
    LawfulNormedAddGroupOps (A × B) where
  toLawfulAddGroupOps := inferInstance
  rnorm_zero := by
    rw [toReal_rnorm_prod]
    change Real.sqrt (‖(0 : A)‖ ^ 2 + ‖(0 : B)‖ ^ 2) = 0
    simp
  rnorm_neg x := by
    rw [toReal_rnorm_prod, toReal_rnorm_prod]
    change Real.sqrt (‖-x.1‖ ^ 2 + ‖-x.2‖ ^ 2) = Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)
    rw [norm_neg, norm_neg]
  rnorm_add_le x y := by
    rw [toReal_rnorm_prod, toReal_rnorm_prod, toReal_rnorm_prod]
    change Real.sqrt (‖x.1 + y.1‖ ^ 2 + ‖x.2 + y.2‖ ^ 2) ≤
      Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) + Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    exact Real.sqrt_sq_add_sq_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (norm_add_le _ _) (norm_add_le _ _)
  eq_zero_of_rnorm_eq_zero x h := by
    rw [toReal_rnorm_prod] at h
    change Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) = 0 at h
    rw [Real.sqrt_eq_zero (by positivity), add_eq_zero_iff_of_nonneg (by positivity)
      (by positivity), sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero] at h
    exact Prod.ext h.1 h.2

end NumLean
