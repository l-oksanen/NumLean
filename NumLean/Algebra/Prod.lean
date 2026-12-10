/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Ring.Basic
public import NumLean.Algebra.Bridge.Field
public import NumLean.Algebra.Bridge.Group
public import NumLean.Algebra.Bridge.Normed
public import NumLean.Algebra.Bridge.Ring
public import NumLean.Algebra.Module
public import NumLean.Algebra.Normed
public import NumLean.Algebra.NormedLemmas
public import NumLean.Mathlib.Analysis.InnerProductSpace.ProdPi
public import NumLean.Mathlib.Analysis.SpecialFunctions.Sqrt
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ROps
public import NumLean.Scalar.ROpsLemmas
public import NumLean.Scalar.Real

/-!
# Algebra instances on products

The operation classes of `NumLean/Algebra/{Group,Ring,Field}.lean` on `A × B`, componentwise,
and the product norm: the L2 `rnorm`, the normed group and ring laws, and the lawful `RNorm`
instances (`instLawfulRNormProd`, `instLawfulRNormInnerProd`) for products of lawful components.

The theorems here are the ones the instances need; there is no lemma file.
-/

@[expose] public section

namespace NumLean

instance {A B : Type _} [AddMonoidOps A] [AddMonoidOps B] : AddMonoidOps (A × B) where
  nsmul n a := ⟨AddMonoidOps.nsmul n a.1, AddMonoidOps.nsmul n a.2⟩

instance {A B : Type _} [AddMonoidOps A] [LawfulAddMonoidOps A]
    [AddMonoidOps B] [LawfulAddMonoidOps B] : LawfulAddMonoidOps (A × B) := by
  let : AddCommMonoid A := NumLean.Bridge.instAddCommMonoidOfOps
  let : AddCommMonoid B := NumLean.Bridge.instAddCommMonoidOfOps
  exact instLawfulAddMonoidOpsOfAddCommMonoid

instance {A B : Type _} [MonoidOps A] [MonoidOps B] : MonoidOps (A × B) where
  npow n a := ⟨MonoidOps.npow n a.1, MonoidOps.npow n a.2⟩

instance {A B : Type _} [MonoidOps A] [LawfulMonoidOps A]
    [MonoidOps B] [LawfulMonoidOps B] : LawfulMonoidOps (A × B) := by
  let : CommMonoid A := NumLean.Bridge.instCommMonoidOfOps
  let : CommMonoid B := NumLean.Bridge.instCommMonoidOfOps
  exact instLawfulMonoidOpsOfCommMonoid

instance {A B : Type _} [AddGroupOps A] [AddGroupOps B] : AddGroupOps (A × B) where
  zsmul n a := ⟨AddGroupOps.zsmul n a.1, AddGroupOps.zsmul n a.2⟩

instance {A B : Type _} [AddGroupOps A] [LawfulAddGroupOps A]
    [AddGroupOps B] [LawfulAddGroupOps B] : LawfulAddGroupOps (A × B) := by
  let : AddCommGroup A := NumLean.Bridge.instAddCommGroupOfOps
  let : AddCommGroup B := NumLean.Bridge.instAddCommGroupOfOps
  exact instLawfulAddGroupOpsOfAddCommGroup

instance {A B : Type _} [GroupOps A] [GroupOps B] : GroupOps (A × B) where
  zpow n a := ⟨GroupOps.zpow n a.1, GroupOps.zpow n a.2⟩

instance {A B : Type _} [GroupOps A] [LawfulGroupOps A]
    [GroupOps B] [LawfulGroupOps B] : LawfulGroupOps (A × B) := by
  let : CommGroup A := NumLean.Bridge.instCommGroupOfOps
  let : CommGroup B := NumLean.Bridge.instCommGroupOfOps
  exact instLawfulGroupOpsOfCommGroup

instance {R : Type _} {A B : Type _} [Axpy R A] [Axpy R B] : Axpy R (A × B) where
  axpy a x y := ⟨Axpy.axpy a x.1 y.1, Axpy.axpy a x.2 y.2⟩

instance {R : Type _} {A B : Type _} [SMul R A] [Add A] [Axpy R A] [LawfulAxpy R A]
    [SMul R B] [Add B] [Axpy R B] [LawfulAxpy R B] : LawfulAxpy R (A × B) where
  axpy_eq a x y := by
    refine Prod.ext ?_ ?_ <;> simp [Axpy.axpy, LawfulAxpy.axpy_eq]

instance {A B : Type _} [SemiringOps A] [SemiringOps B] : SemiringOps (A × B) where
  nsmul n a := ⟨AddMonoidOps.nsmul n a.1, AddMonoidOps.nsmul n a.2⟩
  npow n a := ⟨MonoidOps.npow n a.1, MonoidOps.npow n a.2⟩
  natCast n := ⟨Nat.cast n, Nat.cast n⟩

instance {A B : Type _} [SemiringOps A] [LawfulSemiringOps A]
    [SemiringOps B] [LawfulSemiringOps B] : LawfulSemiringOps (A × B) := by
  let : CommSemiring A := NumLean.Bridge.instCommSemiringOfOps
  let : CommSemiring B := NumLean.Bridge.instCommSemiringOfOps
  exact instLawfulSemiringOpsOfCommSemiring

instance {A B : Type _} [RingOps A] [RingOps B] : RingOps (A × B) where
  intCast n := ⟨Int.cast n, Int.cast n⟩

instance {A B : Type _} [RingOps A] [LawfulRingOps A]
    [RingOps B] [LawfulRingOps B] : LawfulRingOps (A × B) := by
  let : CommRing A := NumLean.Bridge.instCommRingOfOps
  let : CommRing B := NumLean.Bridge.instCommRingOfOps
  exact instLawfulRingOpsOfCommRing

instance {A B : Type _} [FieldOps A] [FieldOps B] : FieldOps (A × B) where
  nnratCast q := ⟨NNRat.cast q, NNRat.cast q⟩
  ratCast q := ⟨Rat.cast q, Rat.cast q⟩
  nnqsmul q a := ⟨FieldOps.nnqsmul q a.1, FieldOps.nnqsmul q a.2⟩
  qsmul q a := ⟨FieldOps.qsmul q a.1, FieldOps.qsmul q a.2⟩
  ofScientific m s e := ⟨OfScientific.ofScientific m s e, OfScientific.ofScientific m s e⟩

/-!
# Norm on a product

The norm on `A × B` is the L2 combination of the component norms: `rnormSq x = rnormSq x.1 +
rnormSq x.2` and `rnorm x = sqrt (rnormSq x)`, for any real scalar `R` with `ROps R` (so
`Float64^[3] × Float64^[2]` has a norm). `instRNormProd` is the single place that writes it. The
`NormedAddMonoidOps R (A × B)` and `NormedAddGroupOps R (A × B)` instances have no fields: their
`RNorm` parent comes from `instRNormProd` and the algebra from the `Prod` instances of the section
above. `LawfulNormedAddGroupOps (A × B)` holds the five norm laws once; the ring tier
`LawfulNormedRingOps` (`Algebra/Normed.lean`) extends it and adds only `rnorm_mul_le`.

`RNorm` is NumLean's computational norm, decoupled from Mathlib's `Norm`: on a product `rnorm` is the L2 norm,
while Mathlib's `‖·‖` stays the max norm, which gives only the topology, so the two differ on products.
The Mathlib→Ops bridges (priority 50) applied to `Prod.normedAddCommGroup` give a max-norm
`NormedAddGroupOps ℝ (A × B)`. The default-priority instances below hide it from instance search;
it is still reachable as the term `instNormedAddGroupOpsOfNormedAddCommGroup (E := A × B)`. At `ℝ × ℝ`,
`rnorm (3, 4) = 5` but `‖(3, 4)‖ = 4`. So `toReal (rnorm x) = ‖x‖` holds on scalars and tensors but not on
products, where `toReal (rnorm x) = norm₂ 𝕜 x` (`LawfulRNormInner.rnorm_eq_norm₂`, at the product instance
and, for tensors, `Tensor.instLawfulRNormInner`).
-/

/-- The norm of a pair: `rnormSq` is the sum of the `rnormSq` of its components and `rnorm` its
square root.

The component instances come before `[ROps R]`: `R` is an `outParam` of `RNorm`, so it is fixed by
the components before the `ROps R` instance is searched. -/
instance instRNormProd {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] : RNorm (A × B) R where
  rnormSq x := RNorm.rnormSq x.1 + RNorm.rnormSq x.2
  rnorm x := ROps.sqrt (RNorm.rnormSq x.1 + RNorm.rnormSq x.2)

theorem rnormSq_prod_def {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] (x : A × B) :
    RNorm.rnormSq x = RNorm.rnormSq x.1 + RNorm.rnormSq x.2 := rfl

theorem rnorm_prod_def {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] (x : A × B) :
    RNorm.rnorm x = ROps.sqrt (RNorm.rnormSq x) := rfl

instance instNormedAddMonoidOpsProd {R A B : Type _} [NormedAddMonoidOps R A]
    [NormedAddMonoidOps R B] [ROps R] : NormedAddMonoidOps R (A × B) where

instance instNormedAddGroupOpsProd {R A B : Type _} [NormedAddGroupOps R A]
    [NormedAddGroupOps R B] [ROps R] : NormedAddGroupOps R (A × B) where

/-! ## Laws

The norm of `A`, `B` and `A × B` is read through the one `toReal` of `R`, so nested products
compose. With lawful components, `toReal (rnorm x)` is the Euclidean combination of the component
values (`toReal_rnorm_prod`), and the norm laws follow from those of the components and Minkowski's
inequality in `ℝ²` (`Real.sqrt_sq_add_sq_le`). -/

theorem toReal_rnormSq_prod {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] [ToReal R]
    [LawfulROps R] (x : A × B) :
    toReal (RNorm.rnormSq x) = toReal (RNorm.rnormSq x.1) + toReal (RNorm.rnormSq x.2) :=
  LawfulRCOps.toReal_add (K := R) _ _

theorem toReal_rnorm_prod {R A B : Type _} [RNorm A R] [AddGroupOps A] [RNorm B R] [AddGroupOps B]
    [ROps R] [ToReal R] [LawfulROps R] [LawfulNormedAddGroupOps A] [LawfulNormedAddGroupOps B]
    (x : A × B) :
    toReal (RNorm.rnorm x) =
      Real.sqrt (toReal (RNorm.rnorm x.1) ^ 2 + toReal (RNorm.rnorm x.2) ^ 2) := by
  rw [rnorm_prod_def, LawfulROps.toReal_sqrt, toReal_rnormSq_prod,
    LawfulNormedAddGroupOps.rnorm_sq, LawfulNormedAddGroupOps.rnorm_sq]

open scoped Bridge in
/-- The component bounds come from the bridged normed groups, where `‖a‖ = toReal (rnorm a)` by
`rfl`. -/
instance instLawfulNormedAddGroupOpsProd {R A B : Type _} [RNorm A R] [AddGroupOps A]
    [RNorm B R] [AddGroupOps B] [ROps R] [ToReal R] [LawfulROps R] [LawfulNormedAddGroupOps A]
    [LawfulNormedAddGroupOps B] :
    LawfulNormedAddGroupOps (A × B) where
  toLawfulAddGroupOps := inferInstance
  rnorm_sq x := by
    rw [toReal_rnorm_prod, Real.sq_sqrt (by positivity), toReal_rnormSq_prod,
      LawfulNormedAddGroupOps.rnorm_sq, LawfulNormedAddGroupOps.rnorm_sq]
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

/-! # Normed rings on a product

`LawfulNormedRingOps (A × B)` extends the group tier `instLawfulNormedAddGroupOpsProd` and the ring
laws of the ring instances on products, and proves only `rnorm_mul_le`, which holds for the L2 norm:
`|a₁b₁|² + |a₂b₂|² ≤ (|a₁|² + |a₂|²)(|b₁|² + |b₂|²)`.

There is no `LawfulNormedFieldOps` on a product: zero divisors break `LawfulFieldOps`, and
`rnorm_mul` fails on `(1, 0) * (0, 1)` for both the max and the L2 norm. -/

open scoped Bridge in
/-- The component bounds come from the bridged normed rings, where `‖a‖ = toReal (rnorm a)` by
`rfl`. -/
instance instLawfulNormedRingOpsProd {R A B : Type _} [RNorm A R] [RingOps A] [RNorm B R]
    [RingOps B] [ROps R] [ToReal R] [LawfulROps R] [LawfulNormedRingOps A]
    [LawfulNormedRingOps B] :
    LawfulNormedRingOps (A × B) where
  toLawfulNormedAddGroupOps := inferInstance
  __ := (inferInstance : LawfulRingOps (A × B))
  rnorm_mul_le x y := by
    rw [toReal_rnorm_prod, toReal_rnorm_prod, toReal_rnorm_prod]
    change Real.sqrt (‖x.1 * y.1‖ ^ 2 + ‖x.2 * y.2‖ ^ 2) ≤
      Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) * Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    exact Real.sqrt_sq_add_sq_le_mul (norm_nonneg _) (norm_nonneg _) (norm_mul_le _ _)
      (norm_mul_le _ _)

/-- `rnorm x = √(rnorm x.1² + rnorm x.2²)` on a product of components with a lawful `ℝ`-valued
norm. -/
private theorem rnorm_prod_eq_sqrt {X Y : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [RNorm X ℝ] [LawfulRNorm X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [RNorm Y ℝ] [LawfulRNorm Y] (v : X × Y) :
    RNorm.rnorm v = Real.sqrt (RNorm.rnorm v.1 ^ 2 + RNorm.rnorm v.2 ^ 2) := by
  rw [LawfulRNorm.rnorm_sq, LawfulRNorm.rnorm_sq]
  rfl

/-- Products of lawful components, with NumLean's L2 `instRNormProd`
`rnorm x = √(rnorm x.1² + rnorm x.2²)`. -/
instance instLawfulRNormProd {X Y : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [RNorm X ℝ] [LawfulRNorm X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [RNorm Y ℝ] [LawfulRNorm Y] : LawfulRNorm (X × Y) where
  rnorm_sq v := by
    rw [rnorm_prod_eq_sqrt, Real.sq_sqrt (by positivity), LawfulRNorm.rnorm_sq,
      LawfulRNorm.rnorm_sq]
    rfl
  rnorm_add_le u v := by
    rw [rnorm_prod_eq_sqrt, rnorm_prod_eq_sqrt, rnorm_prod_eq_sqrt]
    exact Real.sqrt_sq_add_sq_le (LawfulRNorm.rnorm_nonneg _) (LawfulRNorm.rnorm_nonneg _)
      (LawfulRNorm.rnorm_nonneg _) (LawfulRNorm.rnorm_nonneg _) (LawfulRNorm.rnorm_nonneg _)
      (LawfulRNorm.rnorm_nonneg _) (LawfulRNorm.rnorm_add_le _ _) (LawfulRNorm.rnorm_add_le _ _)
  rnorm_smul c v := by
    rw [rnorm_prod_eq_sqrt, rnorm_prod_eq_sqrt, Prod.smul_fst, Prod.smul_snd,
      LawfulRNorm.rnorm_smul, LawfulRNorm.rnorm_smul, mul_pow, mul_pow, ← mul_add,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)]
  continuous_rnorm := by
    have h : (RNorm.rnorm : X × Y → ℝ) = fun x =>
        Real.sqrt (RNorm.rnorm x.1 ^ 2 + RNorm.rnorm x.2 ^ 2) :=
      funext fun x => rnorm_prod_eq_sqrt x
    have hX := LawfulRNorm.continuous_rnorm (X := X)
    have hY := LawfulRNorm.continuous_rnorm (X := Y)
    rw [h]
    exact Real.continuous_sqrt.comp
      (((hX.comp continuous_fst).pow 2).add ((hY.comp continuous_snd).pow 2))

/-- Products of components whose `rnormSq` is `re ⟪v, v⟫`, with the L2 `instRNormProd` and the sum
`instInnerProd`. -/
instance instLawfulRNormInnerProd {𝕜 : Type} [RCLike 𝕜] {X Y : Type} [Inner 𝕜 X] [RNorm X ℝ]
    [LawfulRNormInner 𝕜 X] [Inner 𝕜 Y] [RNorm Y ℝ] [LawfulRNormInner 𝕜 Y] :
    LawfulRNormInner 𝕜 (X × Y) where
  rnormSq_eq_re_inner v := by
    change RNorm.rnormSq v.1 + RNorm.rnormSq v.2 = RCLike.re (inner 𝕜 v.1 v.1 + inner 𝕜 v.2 v.2)
    rw [map_add, LawfulRNormInner.rnormSq_eq_re_inner (𝕜 := 𝕜) v.1,
      LawfulRNormInner.rnormSq_eq_re_inner (𝕜 := 𝕜) v.2]
  rnorm_eq_norm₂ v := by
    change Real.sqrt (RNorm.rnormSq v.1 + RNorm.rnormSq v.2) =
      Real.sqrt (RCLike.re (inner 𝕜 v.1 v.1 + inner 𝕜 v.2 v.2))
    rw [map_add, LawfulRNormInner.rnormSq_eq_re_inner (𝕜 := 𝕜) v.1,
      LawfulRNormInner.rnormSq_eq_re_inner (𝕜 := 𝕜) v.2]

end NumLean
