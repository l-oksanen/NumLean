/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Algebra.Module
public import NumLean.Algebra.Normed
public import NumLean.Algebra.NormedLemmas
public import NumLean.Mathlib.AdjointSpace.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import NumLean.Scalar.RCOpsLemmas
public import NumLean.Scalar.Real
public import NumLean.Scalar.ROpsLemmas

/-!
# Normed tensors

`Tensor X I` over a lawful NumLean scalar `K` is a Mathlib normed group (`instNormedAddCommGroup`,
`norm_def : ‖x‖ = toReal (rnorm x)`), complete (`instCompleteSpace`), and, over a NumLean real
scalar, a `NormedSpace` and an `InnerProductSpace` (`instNormedSpace`, `instInnerProductSpace`)
whose flat coordinates `toRnIsometryEquiv` are an isometry onto `EuclideanSpace ℝ (Fin (nI * nX))`
(`norm_toRn`, `dist_toRn`). The inner-product laws of `dot` (`star_inner`, `dot_add_left`,
`dot_smul_left`) and `norm_sq_eq_toReal_re_inner`, `norm_smul_eq` are stated here. The instances
over a Mathlib `RCLike` scalar (`ℝ`, `ℂ`) are in `Tensor/Algebra/NormedRCLike.lean`, the other
lemmas in `Tensor/Algebra/NormedLemmas.lean`; the `AddCommGroup` and `Module` instances are in
`Tensor/Algebra/Module.lean`.

Instances (here):
* `instLawfulNormedAddGroupOps`: the laws of the norm `rnorm` (`LawfulNormedAddGroupOps`);
* `instNormedAddCommGroup`: Mathlib's normed group, with `‖x‖ = toReal (rnorm x)`;
* `instCompleteSpace`: `Tensor X I` is complete;
* `instNormedSpace`, `instInnerProductSpace`: `NormedSpace` and `InnerProductSpace` over a NumLean
  real scalar.

## Design

One source per class: `Inner K (Tensor X I)` is the computable,
sesquilinear `dot` (`Products.lean`, `⟪x, y⟫ = ∑ star xᵢ * yᵢ`), `rnorm x = sqrt (re ⟪x, x⟫)`
(`Ops.lean`), and Mathlib's `NormedAddCommGroup`, `NormedSpace`, `InnerProductSpace` and
`CompleteSpace` are built from them through the `NumLean.Bridge` terms: `‖x‖ = toReal (rnorm x)`
and `⟪x, y⟫ = x.dot y` hold by `rfl`. The flat formulas (`‖x‖ = √(∑ ‖xᵢ‖²)` and friends) are
lemmas. The norm laws and completeness are read off the canonical `flatEquiv : Tensor X I ≃
(Fin (nI * nX) → K)` (`ToRn.lean`), which is additive and `K`-homogeneous (`flatEquiv_add`, …) and
an isometry onto `ℓ²(Fin (nI * nX), K)` (`norm_toLp_flatEquiv`, private); `instCompleteSpace`
builds that isometry locally.

The scalar `K` is a lawful NumLean scalar over a lawful real scalar `R`
(`[ROps R] [RCOps R K] [ToReal R] [LawfulROps R] [LawfulRCOps (R := R) K]`; the one `toReal` of
`R` reads the norms and the real and imaginary parts): a real scalar (`K := R`, e.g. `ℝ`) or a
complex one (e.g. `ℂ` over `ℝ`). Nothing is required of `X` beyond its flat representation.
`NormedAddCommGroup` and `CompleteSpace` are generic in `K`. Mathlib's `NormedSpace K`/
`InnerProductSpace K` need Mathlib's view of `K` as a normed field/`RCLike`, given in two ways:
* a NumLean real scalar `K` (`[ROps K] …`): `Bridge.instNormedFieldOfOps`/`rclikeOfRCOps K`.
  At `K := ℝ`, `Bridge.instNormedFieldOfOps` (hence the norm and `NormedSpace`) is Mathlib's own
  instance at instance transparency, and so is `rclikeOfRCOps ℝ` (`ToReal.ofReal` is the identity on
  `ℝ`); at `ℝ` the `InnerProductSpace` found is `instInnerProductSpaceRCLike`;
* a Mathlib `[RCLike K]` (`ℝ`, `ℂ`): Mathlib's instance itself (`NormedRCLike.lean`). A bridged
  `RCLike ℂ` would not do: its metric `‖z - w‖` is not definitionally Mathlib's `dist` on `ℂ`, so
  `InnerProductSpace ℂ` stated over it is not found for Mathlib's `ℂ`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor

open Tensor


variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

open TensorRingOps

section Normed

variable [HasDefaultFlatRepr K Ks]

/- `ROps R` before `RCOps R K`, which takes its `FieldOps R`. Instance search still fixes `R` from
`K` first: `R` is an `outParam` of `RCOps`, and the `ROps R` goal waits for it. -/
variable {R : Type} [ROps R] [RCOps R K] [ToReal R] [LawfulROps R] [LawfulRCOps (R := R) K]

omit [LawfulROps R] in
private theorem Lemmas.reK_star_mul_self (a : K) :
    toReal (RCOps.re (R := R) (star a * a)) = toReal (RNorm.rnorm (R := R) a) ^ 2 := by
  rw [LawfulRCOps.mul_re, LawfulRCOps.conj_re, LawfulRCOps.conj_im,
    LawfulNormedAddGroupOps.rnorm_sq, LawfulRCOps.rnormSq_eq_def]
  ring

variable [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

section BridgeInner

open scoped Bridge

omit [LawfulROps R] in
/-- Conjugate symmetry of the sesquilinear `dot`: `star ⟪y, x⟫ = ⟪x, y⟫`. -/
theorem Lemmas.star_inner (x y : Tensor X I) : star (inner K y x) = inner K x y := by
  change star (y.dot x) = x.dot y
  rw [dot_eq_sum_data, dot_eq_sum_data]
  refine (map_sum (LawfulRCOps.starAddMonoidHom (R := R) (K := K)) _ _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  rw [LawfulRCOps.starAddMonoidHom_apply, LawfulRCOps.star_mul, LawfulRCOps.star_star, mul_comm]

omit [LawfulROps R] in
theorem Lemmas.dot_add_left (x y z : Tensor X I) :
    inner K (x + y) z = inner K x z + inner K y z := by
  change (x + y).dot z = x.dot z + y.dot z
  rw [dot_eq_sum_data, dot_eq_sum_data, dot_eq_sum_data, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [flatEquiv_apply_get]
  rw [get_data_add, LawfulRCOps.star_add, add_mul]

omit [LawfulROps R] in
theorem Lemmas.dot_smul_left (a : K) (x y : Tensor X I) :
    inner K (a • x) y = star a * inner K x y := by
  change (a • x).dot y = star a * x.dot y
  rw [dot_eq_sum_data, dot_eq_sum_data, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [flatEquiv_apply_get]
  rw [get_data_smul, LawfulRCOps.star_mul, mul_comm (star _) (star a), mul_assoc]

omit [LawfulROps R] in
/-- `re ⟪x, x⟫ = ∑ₖ ‖xₖ‖²` over the flat coordinates. -/
private theorem Lemmas.toReal_re_inner_self (x : Tensor X I) :
    toReal (RCOps.re (R := R) (inner K x x)) =
      ∑ k : Fin (nI * nX), toReal (RNorm.rnorm (R := R) (flatEquiv x k)) ^ 2 := by
  change toReal (RCOps.re (R := R) (x.dot x)) = _
  rw [dot_eq_sum_data]
  exact (map_sum (LawfulRCOps.reAddMonoidHom (R := R) (K := K)) _ _).trans
    (Finset.sum_congr rfl fun k _ => reK_star_mul_self _)

/-- The tensor norm in flat coordinates: `‖x‖ = √(∑ₖ ‖xₖ‖²)`. -/
private theorem Lemmas.toReal_rnorm_eq_sqrt_sum (x : Tensor X I) :
    toReal (RNorm.rnorm (R := R) x) =
      Real.sqrt (∑ k : Fin (nI * nX), toReal (RNorm.rnorm (R := R) (flatEquiv x k)) ^ 2) := by
  rw [rnorm_def, LawfulROps.toReal_sqrt]
  exact congrArg Real.sqrt (toReal_re_inner_self x)

/-- The norm of the flat coordinates `flatEquiv x` in `ℓ²(Fin (nI * nX), K)` (bridged normed field
`K`) is the tensor norm. -/
private theorem Lemmas.norm_toLp_flatEquiv (x : Tensor X I) :
    ‖(WithLp.toLp 2 (flatEquiv x) : PiLp 2 fun _ : Fin (nI * nX) => K)‖ =
      toReal (RNorm.rnorm (R := R) x) := by
  rw [toReal_rnorm_eq_sqrt_sum, PiLp.norm_eq_of_L2]
  rfl

instance instLawfulNormedAddGroupOps : LawfulNormedAddGroupOps (Tensor X I) where
  rnorm_sq x := by
    rw [rnorm_def, LawfulROps.toReal_sqrt, Real.sq_sqrt]
    · rfl
    · change 0 ≤ toReal (RCOps.re (R := R) (inner K x x))
      rw [toReal_re_inner_self]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rnorm_zero := by
    rw [← norm_toLp_flatEquiv, flatEquiv_zero, WithLp.toLp_zero, norm_zero]
  rnorm_neg x := by
    rw [← norm_toLp_flatEquiv, ← norm_toLp_flatEquiv, flatEquiv_neg, WithLp.toLp_neg, norm_neg]
  rnorm_add_le x y := by
    rw [← norm_toLp_flatEquiv, ← norm_toLp_flatEquiv, ← norm_toLp_flatEquiv, flatEquiv_add,
      WithLp.toLp_add]
    exact norm_add_le _ _
  eq_zero_of_rnorm_eq_zero x h := by
    change toReal (RNorm.rnorm (R := R) _) = 0 at h
    rw [← norm_toLp_flatEquiv, norm_eq_zero, ← WithLp.toLp_zero 2, ← flatEquiv_zero (X := X) (I := I),
      (WithLp.toLp_injective 2).eq_iff] at h
    exact flatEquiv.injective h

end BridgeInner

/-- `‖x‖ := toReal (rnorm x)`, `dist x y := ‖x - y‖` (`Bridge.instNormedAddCommGroupOfOps`). -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Tensor X I) :=
  Bridge.instNormedAddCommGroupOfOps

theorem Lemmas.norm_def (x : Tensor X I) : ‖x‖ = toReal (RNorm.rnorm (R := R) x) := rfl

/-- `‖x‖² = re ⟪x, x⟫`. -/
theorem Lemmas.norm_sq_eq_toReal_re_inner (x : Tensor X I) :
    ‖x‖ ^ 2 = toReal (RCOps.re (R := R) (inner K x x)) := by
  rw [norm_def, toReal_rnorm_eq_sqrt_sum, toReal_re_inner_self,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

section BridgeComplete

open scoped Bridge

/-- `‖a • x‖ = ‖a‖ ‖x‖` with the scalar norm `toReal (rnorm a)` of `K`. -/
theorem Lemmas.norm_smul_eq (a : K) (x : Tensor X I) :
    ‖a • x‖ = toReal (RNorm.rnorm (R := R) a) * ‖x‖ := by
  rw [norm_def, norm_def, ← norm_toLp_flatEquiv, ← norm_toLp_flatEquiv, flatEquiv_smul,
    WithLp.toLp_smul, norm_smul]
  rfl

/-- Finite tensors over a lawful scalar are complete: `K` is complete
(`LawfulRCOps.complete`), hence so is `ℓ²(Fin (nI * nX), K)`, which `Tensor X I` is isometric to
through `flatEquiv`. -/
instance instCompleteSpace : CompleteSpace (Tensor X I) :=
  haveI : CompleteSpace K := Bridge.completeSpace_of_lawfulRCOps (R := R)
  let e : Tensor X I ≃ᵢ PiLp 2 (fun _ : Fin (nI * nX) => K) :=
    { toEquiv := flatEquiv.trans (WithLp.equiv 2 _).symm
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        change dist (WithLp.toLp 2 (flatEquiv x)) (WithLp.toLp 2 (flatEquiv y)) = dist x y
        rw [dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub, ← flatEquiv_sub,
          norm_toLp_flatEquiv]
        rfl }
  e.completeSpace

end BridgeComplete

end Normed

/-! #### `NormedSpace`/`InnerProductSpace` over a NumLean real scalar -/

section NormedReal

section Map

variable [ROps K] [ToReal K] [LawfulROps K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K]
  [LawfulTensorRingOps Ks K]

@[simp]
theorem Lemmas.toRn_add (x y : Tensor X I) : toRn (x + y) = toRn x + toRn y := by
  ext k; simp [LawfulRCOps.toReal_add (K := K)]

@[simp]
theorem Lemmas.toRn_neg (x : Tensor X I) : toRn (-x) = -toRn x := by
  ext k; simp [LawfulRCOps.toReal_neg (K := K)]

@[simp]
theorem Lemmas.toRn_sub (x y : Tensor X I) : toRn (x - y) = toRn x - toRn y := by
  ext k; simp [sub_eq_add_neg]

@[simp]
theorem Lemmas.toRn_smul (a : K) (x : Tensor X I) : toRn (a • x) = toReal a • toRn x := by
  ext k; simp [LawfulROps.toReal_mul]

open scoped Bridge in
/-- The inner product `dot` in flat coordinates (`star` is the identity on a real scalar). -/
theorem Lemmas.toReal_inner (x y : Tensor X I) :
    toReal (inner K x y) = inner ℝ (toRn x) (toRn y) := by
  change toReal (x.dot y) = _
  rw [dot_eq_sum_data]
  refine (map_sum (LawfulROps.toRealHom (R := K)) _ _).trans ?_
  simp only [LawfulROps.toRealHom_apply]
  simp only [PiLp.inner_apply, toRn_apply, LawfulROps.toReal_mul, LawfulROps.star_eq]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_comm]

/-- The tensor norm in flat coordinates. -/
theorem Lemmas.norm_toRn (x : Tensor X I) : ‖toRn x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_toReal_re_inner,
    LawfulROps.re_eq]
  rw [toReal_inner, real_inner_self_eq_norm_sq]

theorem Lemmas.dist_toRn (x y : Tensor X I) : dist (toRn x) (toRn y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← toRn_sub, norm_toRn]

/-- Flat coordinates as an isometric bijection onto a Euclidean space, with inverse `fromRn`. -/
noncomputable def toRnIsometryEquiv : Tensor X I ≃ᵢ EuclideanSpace ℝ (Fin (nI * nX)) where
  toFun := toRn
  invFun := fromRn
  left_inv := fromRn_toRn
  right_inv := toRn_fromRn
  isometry_toFun := Isometry.of_dist_eq fun x y => dist_toRn x y

section BridgeSpaces

open scoped Bridge

/-- `NormedSpace K` with `K`'s bridged normed field (Mathlib's `ℝ` at `K := ℝ`). -/
noncomputable instance instNormedSpace :
    @NormedSpace K (Tensor X I) Bridge.instNormedFieldOfOps _ :=
  { (Bridge.instModuleOfOps : Module K (Tensor X I)) with
    norm_smul_le := by
      intro a x
      rw [norm_smul_eq]
      rfl }

/-- `InnerProductSpace K` with `inner := dot` (`toInner` is the `Products.lean` instance) and
`K`'s `RCLike` structure `rclikeOfRCOps K`. At `K := ℝ` this is Mathlib's `RCLike ℝ` at instance
transparency (`ToReal.ofReal` is the identity on `ℝ`); at `ℝ` the instance found is
`instInnerProductSpaceRCLike`. -/
noncomputable instance instInnerProductSpace :
    @InnerProductSpace K (Tensor X I) (rclikeOfRCOps K) _ :=
  -- The laws are elaborated before `rclikeOfRCOps K` is in scope (with it, `RCOps ?R K` and
  -- `Zero K` would also be found through `RCLike K`).
  have norm_sq := norm_sq_eq_toReal_re_inner (R := K) (X := X) (I := I) (Ks := Ks)
  have conj_symm := star_inner (R := K) (X := X) (I := I) (Ks := Ks)
  have add_left := dot_add_left (R := K) (X := X) (I := I) (Ks := Ks)
  have smul_left := dot_smul_left (R := K) (X := X) (I := I) (Ks := Ks)
  letI := rclikeOfRCOps K
  { (instNormedSpace : NormedSpace K (Tensor X I)) with
    toInner := instInnerTensor
    norm_sq_eq_re_inner := norm_sq
    conj_inner_symm := conj_symm
    add_left := add_left
    smul_left := fun x y r => smul_left r x y }

end BridgeSpaces

end Map

end NormedReal

end NumLean.Tensor
