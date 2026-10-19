/-
Copyright (c) 2025 Tomas Skrivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Skrivan
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import NumLean.Data.Prod.Algebra.Inner
public import NumLean.Meta.HierarchyGraph

/-!

# Adjoint space

In this module we define the type class `AdjointSpace 𝕜 E` which is a
generalization of `InnerProductSpace 𝕜 E`, as it does not require the condition `‖x‖^2 = ⟪x,x⟫`
but instead the condition `∃ (c > 0) (d > 0), c • ‖x‖^2 ≤ ⟪x,x⟫ ≤ d • ‖x‖^2`.
Instead `E` is equipped with a L₂ norm `norm₂ 𝕜 x = √(re ⟪x,x⟫)`.

This allows us to define the inner product space structure on product types `E × F` and
pi types `ι → E`, which would otherwise not be possible due to the use of max norm on these types.

`AdjointSpace 𝕜 E` is a `Prop` mixin over a given `[Inner 𝕜 E]`: its fields are the laws of
`InnerProductSpace.Core` for that `Inner` plus the topological equivalence of norms. It carries
no data, and there is no instance deriving `Inner 𝕜 E` or `InnerProductSpace.Core 𝕜 E` from it;
every type keeps its single `Inner` instance. `AdjointSpace.toCore` repackages the laws as a
`InnerProductSpace.Core` when a proof needs it.

We define the following maps:

- `InnerProductSpace 𝕜 E → AdjointSpace 𝕜 E` where `norm₂ 𝕜 x = ‖x‖`.
- `AdjointSpace 𝕜 E → InnerProductSpace 𝕜 (WithLp 2 E)` which uses the fact that the norm
  defined on `WithLp 2 E` is L₂ norm. These instances are `scoped` in `NumLean.AdjointSpace`.

-/

@[expose] public section

namespace NumLean

open RCLike ComplexConjugate

/-- L₂ norm `√(re ⟪x, x⟫)` of `x` w.r.t. the given `Inner 𝕜 E`.

The scalar `𝕜` is explicit as it is not determined by `x`. The notation `‖x‖₂` for `norm₂ 𝕜 x` is
declared locally (like `⟪x, y⟫`) in the sections that fix `𝕜`; there is no global one. -/
noncomputable def norm₂ (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [Inner 𝕜 E] (x : E) : ℝ :=
  √(re (inner 𝕜 x x))

/-- Effectively as `InnerProductSpace 𝕜 E` but it does not requires that `‖x‖^2 = ⟪x,x⟫`. It is
only required that they are equivalent `∃ (c > 0) (d > 0), c • ‖x‖^2 ≤ ⟪x,x⟫ ≤ d • ‖x‖^2`. The main
purpose of this class is to provide inner product space structure on product types `ExF` and
pi types `ι → E` without using `WithLp` gadget.

The class is a `Prop` over a given `Inner 𝕜 E`. If you want to access L₂ norm use
`norm₂ 𝕜 x = √(re ⟪x,x⟫)`.

This class induces `InnerProductSpace 𝕜 (WithLp 2 E)` (scoped instances in `NumLean.AdjointSpace`)
which equips `‖·‖` on `X` with L₂ norm. This is very useful when translating results from
`InnerProductSpace` to `AdjointSpace` together with `toL2 : E →L[𝕜] (WithLp 2 E)` and
`fromL2 : (WithLp 2 E) →L[𝕜] E`.

In short we have these implications:
```
  InnerProductSpace 𝕜 E → AdjointSpace 𝕜 E
  AdjointSpace 𝕜 E → InnerProductSpace 𝕜 (WithLp 2 E)
```

The reason behind this type class is that with current mathlib design the requirement
`‖x‖^2 = ⟪x,x⟫` prevents us to give inner product space structure on product type `E×F` and pi
type `ι → E` as they are equipped with max norm. One has to work with `WithLp 2 (E×F)` and
`WithLp 2 (ι → E)`. This places quite a bit inconvenience on users in certain scenarios.
In particular, the main motivation behind this class is to make computations of `adjFDeriv` and
`gradient` easy.
-/
@[hierarchy_graph algebra_lawful]
class AdjointSpace (𝕜 : Type*) (E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Inner 𝕜 E] : Prop where
  /-- Conjugate symmetry of the inner product. -/
  conj_inner_symm : ∀ x y : E, conj (inner 𝕜 y x) = inner 𝕜 x y
  /-- Nonnegativity of `re ⟪x, x⟫`. -/
  re_inner_nonneg : ∀ x : E, 0 ≤ re (inner 𝕜 x x)
  /-- Additivity in the first argument. -/
  add_left : ∀ x y z : E, inner 𝕜 (x + y) z = inner 𝕜 x z + inner 𝕜 y z
  /-- Conjugate homogeneity in the first argument. -/
  smul_left : ∀ (x y : E) (r : 𝕜), inner 𝕜 (r • x) y = conj r * inner 𝕜 x y
  /-- Definiteness of the inner product. -/
  definite : ∀ x : E, inner 𝕜 x x = 0 → x = 0
  /-- Norm induced by inner product is topologically equivalent to the given norm on E. -/
  inner_top_equiv_norm : ∃ c d : ℝ,
    0 < c ∧ 0 < d ∧
    ∀ x : E, (c • ‖x‖^2 ≤ re (inner 𝕜 x x)) ∧ (re (inner 𝕜 x x) ≤ d • ‖x‖^2)

section BasicInstances

/-- The laws of an `AdjointSpace` as `InnerProductSpace.Core`, for the given `Inner`.

It is reducible so that `toCore.toInner` is the given `Inner` at instance transparency. It is not
an instance. -/
@[reducible]
def AdjointSpace.toCore {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Inner 𝕜 E] [h : AdjointSpace 𝕜 E] : InnerProductSpace.Core 𝕜 E where
  toInner := inferInstance
  conj_inner_symm := h.conj_inner_symm
  re_inner_nonneg := h.re_inner_nonneg
  add_left := h.add_left
  smul_left := h.smul_left
  definite := h.definite

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*}

local notation "‖" x "‖₂" => norm₂ 𝕜 x

lemma norm₂_nonneg [Inner 𝕜 E] (x : E) : 0 ≤ ‖x‖₂ := Real.sqrt_nonneg _

lemma norm₂_sq_eq_re_inner [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E]
    [AdjointSpace 𝕜 E] (x : E) : ‖x‖₂ ^ 2 = re (inner 𝕜 x x) :=
  Real.sq_sqrt (AdjointSpace.re_inner_nonneg x)

lemma norm₂_eq_norm [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x : E) : ‖x‖₂ = ‖x‖ := by
  rw [norm₂, ← norm_sq_eq_re_inner (𝕜 := 𝕜), Real.sqrt_sq (norm_nonneg _)]

set_option backward.isDefEq.respectTransparency false in
instance instAdjointSpaceOfInnerProductSpace [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    AdjointSpace 𝕜 E where
  conj_inner_symm := inner_conj_symm
  re_inner_nonneg := fun x => by rw [← norm_sq_eq_re_inner (𝕜 := 𝕜)]; positivity
  add_left := inner_add_left
  smul_left := inner_smul_left
  definite := fun x h => inner_self_eq_zero.1 h
  inner_top_equiv_norm := by
    refine ⟨1, 1, one_pos, one_pos, fun x => ?_⟩
    rw [← norm_sq_eq_re_inner (𝕜 := 𝕜)]
    simp

end BasicInstances

section AdjointSpace

variable
  {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E] [hE : AdjointSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

local notation "‖" x "‖₂" => norm₂ 𝕜 x

namespace AdjointSpace
/-!

## B. Deriving the inner product structure on `WithLp 2 E` from `AdjointSpace 𝕜 E`

All instances are `scoped` in `NumLean.AdjointSpace`: `WithLp 2 E` has its own norm and inner
product in Mathlib, and these must not be picked up unless the namespace is opened.

-/

/-- Attach L₂ norm to `WithLp 2 E` -/
noncomputable
scoped instance toNormWithL2 : Norm (WithLp 2 E) where
  norm x := norm₂ 𝕜 (WithLp.ofLp x)

/-- Attach inner product to `WithLp 2 E` -/
noncomputable
scoped instance toInnerWithL2 : Inner 𝕜 (WithLp 2 E) where
  inner x y := ⟪WithLp.ofLp x, WithLp.ofLp y⟫

/-- Attach normed group structure to `WithLp 2 E` with L₂ norm. -/
noncomputable
scoped instance toNormedAddCommGroupWithL2 : NormedAddCommGroup (WithLp 2 E) :=
  letI core : InnerProductSpace.Core (𝕜:=𝕜) (F:=E) := AdjointSpace.toCore
  {
  dist_self x := core.toNormedAddCommGroup.dist_self (WithLp.ofLp x)
  dist_comm x y := core.toNormedAddCommGroup.dist_comm (WithLp.ofLp x) (WithLp.ofLp y)
  dist_triangle x y z := core.toNormedAddCommGroup.dist_triangle (WithLp.ofLp x)
    (WithLp.ofLp y) (WithLp.ofLp z)
  eq_of_dist_eq_zero {x y} := by
    intro h
    exact (WithLp.ofLp_injective 2) (core.toNormedAddCommGroup.eq_of_dist_eq_zero
      (x := WithLp.ofLp x) (y := WithLp.ofLp y) h)
  }

omit [NormedAddCommGroup E] [NormedSpace 𝕜 E] hE in
lemma norm_withLp2_eq_norm₂ (x : WithLp 2 E) : ‖x‖ = norm₂ 𝕜 (WithLp.ofLp x) := rfl

/-- Attach normed space structure to `WithLp 2 E` with L₂ norm. -/
noncomputable
scoped instance toNormedSpaceWithL2 : NormedSpace 𝕜 (WithLp 2 E) where
  norm_smul_le := by
    let core : PreInnerProductSpace.Core (𝕜:=𝕜) (F:=E) := AdjointSpace.toCore.toCore
    intro a x
    exact (InnerProductSpace.Core.toNormedSpace (c := core)).norm_smul_le a (WithLp.ofLp x)

/-- Attach inner product space structure to `WithLp 2 E`. -/
noncomputable
scoped instance toInnerProductSpaceWithL2 : InnerProductSpace 𝕜 (WithLp 2 E) where
  norm_sq_eq_re_inner := by
    intro x
    exact norm₂_sq_eq_re_inner (𝕜 := 𝕜) (WithLp.ofLp x)
  conj_inner_symm x y := hE.conj_inner_symm (WithLp.ofLp x) (WithLp.ofLp y)
  add_left x y z := hE.add_left _ _ _
  smul_left x y r := hE.smul_left (WithLp.ofLp x) (WithLp.ofLp y) r

variable (𝕜) in
/-- Continuous linear map from `E` to `WithLp 2 E`.

This map is continuous because we require topological equivalence between `‖·‖` and `‖·‖₂`. -/
noncomputable
def toL2 : E →L[𝕜] WithLp 2 E where
  toFun := (WithLp.equiv 2 _).symm
  map_add' := by simp
  map_smul' := by simp
  cont := by
    apply IsBoundedLinearMap.continuous (𝕜:=𝕜)
    constructor
    · constructor <;> simp
    · obtain ⟨c,d,hc,hd,h⟩ := AdjointSpace.inner_top_equiv_norm (𝕜:=𝕜) (E:=E)
      use √d
      constructor
      · apply Real.sqrt_pos.2 hd
      · intro x
        have h := Real.sqrt_le_sqrt (h x).2
        simp [smul_eq_mul] at h
        exact h

variable (𝕜) in
/-- Continuous linear map from `WithLp 2 E` to `E`.

This map is continuous because we require topological equivalence between `‖·‖` and `‖·‖₂`.
-/
noncomputable
def fromL2 : WithLp 2 E →L[𝕜] E where
  toFun := (WithLp.equiv 2 _)
  map_add' := by simp
  map_smul' := by simp
  cont := by
    apply IsBoundedLinearMap.continuous (𝕜:=𝕜)
    constructor
    · constructor <;> simp
    · obtain ⟨c,d,hc,hd,h⟩ := AdjointSpace.inner_top_equiv_norm (𝕜:=𝕜) (E:=E)
      use (√c)⁻¹
      have hc : 0 < √c := Real.sqrt_pos.2 hc
      constructor
      · apply inv_pos.2 hc
      · intro x
        have h := Real.sqrt_le_sqrt (h ((WithLp.equiv 2 E) x)).1
        simp [smul_eq_mul] at h
        apply (le_inv_mul_iff₀' hc).2
        convert h using 1
        · simp only [WithLp.equiv_apply]
          ring
        · rfl

lemma fromL2_inner_left (x : WithLp 2 E) (y : E) : ⟪fromL2 𝕜 x, y⟫ = ⟪x, toL2 𝕜 y⟫ := rfl

lemma ofLp_inner_left (x : E) (y : WithLp 2 E) : ⟪WithLp.ofLp y, x⟫ = ⟪y, WithLp.toLp 2 x⟫ := by
  exact fromL2_inner_left y x

lemma toL2_inner_left (x : E) (y : WithLp 2 E) : ⟪toL2 𝕜 x, y⟫ = ⟪x, fromL2 𝕜 y⟫ := rfl

lemma toLp_inner_left (x : WithLp 2 E) (y : E) : ⟪WithLp.toLp 2 y, x⟫ = ⟪y, WithLp.ofLp x⟫ := by
  exact toL2_inner_left y x

@[simp]
lemma toL2_fromL2 (x : WithLp 2 E) : toL2 𝕜 (fromL2 𝕜 x) = x := rfl
@[simp]
lemma fromL2_toL2 (x : E) : fromL2 𝕜 (toL2 𝕜 x) = x := rfl

variable (𝕜 E) in
/-- Continuous linear equivalence between `WithLp 2 E` and `E` under `AdjointSpace 𝕜 E`. -/
noncomputable
def equivL2 : (WithLp 2 E) ≃L[𝕜] E where
  toFun := fromL2 𝕜
  invFun := toL2 𝕜
  map_add' := (fromL2 𝕜).1.1.2
  map_smul' := (fromL2 𝕜).1.2
  left_inv := by intro _; rfl
  right_inv := by intro _; rfl
  continuous_toFun := (fromL2 𝕜).2
  continuous_invFun := (toL2 𝕜).2

scoped instance [CompleteSpace E] : CompleteSpace (WithLp 2 E) := by
  have e := (equivL2 𝕜 E)
  have he := ContinuousLinearEquiv.isUniformEmbedding e
  apply (completeSpace_congr (α:=WithLp 2 E) (β:=E) (e:=e) he).2
  infer_instance

end AdjointSpace

open scoped NumLean.AdjointSpace
open NumLean.AdjointSpace

local postfix:90 "†" => starRingEnd _

/-!

## C. Basic properties of the inner product

-/

variable (𝕜) in
lemma ext_inner_left' {x y : E} (h : ∀ v, ⟪v, x⟫ = ⟪v, y⟫) : x = y :=
  (WithLp.equiv 2 E).symm.injective <| ext_inner_left (E := WithLp 2 E) 𝕜 <| by
  simpa [← ofLp_inner_left] using fun v => h (WithLp.ofLp v)

variable (𝕜) in
lemma ext_inner_right' {x y : E} (h : ∀ v, ⟪x, v⟫ = ⟪y, v⟫) : x = y :=
  (WithLp.equiv 2 E).symm.injective <| ext_inner_right (E := WithLp 2 E) 𝕜 <| by
  intro v
  rw [toLp_inner_left, toLp_inner_left]
  exact h (WithLp.ofLp v)

@[simp]
lemma inner_conj_symm' (x y : E) : ⟪y, x⟫† = ⟪x, y⟫ :=
  inner_conj_symm (E:=WithLp 2 E) _ _

lemma inner_smul_left' (x y : E) (r : 𝕜) : ⟪r • x, y⟫ = r† * ⟪x, y⟫ :=
  inner_smul_left (E:=WithLp 2 E) _ _ r

lemma inner_smul_right' (x y : E) (r : 𝕜) : ⟪x, r • y⟫ = r * ⟪x, y⟫ :=
  inner_smul_right (E:=WithLp 2 E) _ _ r

@[simp]
lemma inner_zero_left' (x : E) : ⟪0, x⟫ = 0 :=
  inner_zero_left (E:=WithLp 2 E) _

@[simp]
lemma inner_zero_right' (x : E) : ⟪x, 0⟫ = 0 :=
  inner_zero_right (E:=WithLp 2 E) _

lemma inner_add_left' (x y z : E) : ⟪x + y, z⟫ = ⟪x, z⟫ + ⟪y, z⟫ :=
  inner_add_left (E:=WithLp 2 E) _ _ _

lemma inner_add_right' (x y z : E) : ⟪x, y + z⟫ = ⟪x, y⟫ + ⟪x, z⟫ :=
  inner_add_right (E:=WithLp 2 E) _ _ _

lemma inner_sub_left' (x y z : E) : ⟪x - y, z⟫ = ⟪x, z⟫ - ⟪y, z⟫ :=
  inner_sub_left (E:=WithLp 2 E) _ _ _

lemma inner_sub_right' (x y z : E) : ⟪x, y - z⟫ = ⟪x, y⟫ - ⟪x, z⟫ :=
  inner_sub_right (E:=WithLp 2 E) _ _ _

@[simp]
lemma inner_neg_left' (x y : E) : ⟪-x, y⟫ = -⟪x, y⟫ :=
  inner_neg_left (E:=WithLp 2 E) _ _

@[simp]
lemma inner_neg_right' (x y : E) : ⟪x, -y⟫ = -⟪x, y⟫ :=
  inner_neg_right (E:=WithLp 2 E) _ _

@[simp]
lemma inner_self_eq_zero' {x : E} : ⟪x, x⟫ = 0 ↔ x = 0 := by
  erw [inner_self_eq_zero (E:=WithLp 2 E)]
  simp

@[simp]
lemma inner_sum' {ι : Type*} [Fintype ι] (x : E) (g : ι → E) :
    ⟪x, ∑ i, g i⟫ = ∑ i, ⟪x, g i⟫ := by
  have h1 := inner_sum (𝕜 := 𝕜) (E:=WithLp 2 E) (x := WithLp.toLp 2 x)
    (f := fun i => WithLp.toLp 2 (g i))
  convert h1 (Finset.univ)
  rw [← ofLp_inner_left]
  simp only
  congr
  change _ = (WithLp.linearEquiv 2 𝕜 E) _
  simp

@[fun_prop]
lemma Continuous.inner' {α} [TopologicalSpace α] (f g : α → E)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => ⟪f a, g a⟫) :=
  have hf : Continuous (fun x => toL2 𝕜 (f x)) := by fun_prop
  have hg : Continuous (fun x => toL2 𝕜 (g x)) := by fun_prop
  Continuous.inner (𝕜:=𝕜) (E:=WithLp 2 E) hf hg

end AdjointSpace

section Real

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F] [AdjointSpace ℝ F]

open scoped NumLean.AdjointSpace
open NumLean.AdjointSpace

local notation "⟪" x ", " y "⟫" => inner ℝ x y

local notation "‖" x "‖₂" => norm₂ ℝ x

lemma real_inner_self_nonneg' {x : F} : 0 ≤ re (⟪x, x⟫) :=
  real_inner_self_nonneg (F:=WithLp 2 F)

lemma real_inner_comm' (x y : F) : ⟪y, x⟫ = ⟪x, y⟫ :=
  real_inner_comm (F:=WithLp 2 F) _ _

@[fun_prop]
lemma ContDiffAt.inner' {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun x => ⟪f x, g x⟫) x :=
  have hf : ContDiffAt ℝ n (fun x => toL2 ℝ (f x)) x := by fun_prop
  have hg : ContDiffAt ℝ n (fun x => toL2 ℝ (g x)) x := by fun_prop
  hf.inner ℝ hg

@[fun_prop]
lemma ContDiff.inner' {f g : E → F}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => ⟪f x, g x⟫) :=
  have hf : ContDiff ℝ n (fun x => toL2 ℝ (f x)) := by fun_prop
  have hg : ContDiff ℝ n (fun x => toL2 ℝ (g x)) := by fun_prop
  hf.inner ℝ hg

end Real

section BoundedBilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Inner ℝ E] [AdjointSpace ℝ E]

open scoped NumLean.AdjointSpace
open NumLean.AdjointSpace

local notation "⟪" x ", " y "⟫" => inner ℝ x y

local notation "‖" x "‖₂" => norm₂ ℝ x

lemma isBoundedBilinearMap_inner' :
    IsBoundedBilinearMap ℝ fun p : E × E => ⟪p.1, p.2⟫ where
  add_left := inner_add_left'
  smul_left := fun r x y => by
    simpa using inner_smul_left' x y r
  add_right := inner_add_right'
  smul_right := fun r x y => by
    simpa using inner_smul_right' x y r
  bound := by
    obtain ⟨c, d, hc, hd, h⟩ := AdjointSpace.inner_top_equiv_norm (𝕜 := ℝ) (E := E)
    have hnorm₂ : ∀ x : E, ‖x‖₂ ≤ √d * ‖x‖ := by
      intro x
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hd.le, norm₂_sq_eq_re_inner (𝕜 := ℝ)]
      simpa using (h x).2
    refine ⟨d, hd, fun x y => ?_⟩
    have h1 : ‖⟪x, y⟫‖ ≤ ‖x‖₂ * ‖y‖₂ := by
      have := norm_inner_le_norm (𝕜 := ℝ) (E := WithLp 2 E) (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      exact this
    calc ‖⟪x, y⟫‖ ≤ ‖x‖₂ * ‖y‖₂ := h1
      _ ≤ (√d * ‖x‖) * (√d * ‖y‖) :=
        mul_le_mul (hnorm₂ x) (hnorm₂ y) (norm₂_nonneg _) (by positivity)
      _ = d * ‖x‖ * ‖y‖ := by
        rw [show (√d * ‖x‖) * (√d * ‖y‖) = (√d * √d) * ‖x‖ * ‖y‖ by ring,
          Real.mul_self_sqrt hd.le]

end BoundedBilinear

section Constructions

variable
  {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E] [AdjointSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Inner 𝕜 F] [AdjointSpace 𝕜 F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

open ComplexConjugate RCLike in
/-- `E × F` with the product `Inner` `instInnerProd` and Mathlib's (max) norm is an `AdjointSpace`
when both factors are. -/
instance instAdjointSpaceProd : AdjointSpace 𝕜 (E × F) where
  conj_inner_symm x y := by
    simp only [inner_prod_def, map_add, AdjointSpace.conj_inner_symm]
  re_inner_nonneg x := by
    rw [inner_prod_def, map_add]
    exact add_nonneg (AdjointSpace.re_inner_nonneg x.1) (AdjointSpace.re_inner_nonneg x.2)
  add_left x y z := by
    simp only [inner_prod_def, Prod.fst_add, Prod.snd_add, AdjointSpace.add_left]
    ring
  smul_left x y r := by
    simp only [inner_prod_def, Prod.smul_fst, Prod.smul_snd, AdjointSpace.smul_left]
    ring
  definite x h := by
    rw [inner_prod_def] at h
    have h₁ := AdjointSpace.re_inner_nonneg (𝕜 := 𝕜) x.1
    have h₂ := AdjointSpace.re_inner_nonneg (𝕜 := 𝕜) x.2
    have him₁ : im (⟪x.1, x.1⟫) = 0 := conj_eq_iff_im.1 (AdjointSpace.conj_inner_symm _ _)
    have him₂ : im (⟪x.2, x.2⟫) = 0 := conj_eq_iff_im.1 (AdjointSpace.conj_inner_symm _ _)
    have hre : re (⟪x.1, x.1⟫) + re (⟪x.2, x.2⟫) = 0 := by rw [← map_add, h, map_zero]
    have z₁ : ⟪x.1, x.1⟫ = 0 := RCLike.ext (by simp; linarith) (by simpa using him₁)
    have z₂ : ⟪x.2, x.2⟫ = 0 := RCLike.ext (by simp; linarith) (by simpa using him₂)
    exact Prod.ext (AdjointSpace.definite _ z₁) (AdjointSpace.definite _ z₂)
  inner_top_equiv_norm := by
    obtain ⟨c₁, d₁, hc₁, hd₁, h₁⟩ := AdjointSpace.inner_top_equiv_norm (𝕜 := 𝕜) (E := E)
    have h₁₁ := fun x => (h₁ x).1
    have h₁₂ := fun x => (h₁ x).2
    obtain ⟨c₂, d₂, hc₂, hd₂, h₂⟩ := AdjointSpace.inner_top_equiv_norm (𝕜 := 𝕜) (E := F)
    have h₂₁ := fun x => (h₂ x).1
    have h₂₂ := fun x => (h₂ x).2
    refine ⟨min c₁ c₂, 2 * max d₁ d₂, by positivity, by positivity, ?_⟩
    intro (x, y)
    have : 0 ≤ re ⟪y, y⟫ := AdjointSpace.re_inner_nonneg y
    have : 0 ≤ re ⟪x, x⟫ := AdjointSpace.re_inner_nonneg x
    simp only [Prod.norm_mk, smul_eq_mul, inner_prod_def, map_add]
    constructor
    · by_cases h : ‖x‖ ≤ ‖y‖
      · have : max ‖x‖ ‖y‖ ≤ ‖y‖ := by simp [h]
        calc _ ≤ c₂ * ‖y‖ ^ 2 := by gcongr; simp
            _ ≤ re ⟪y, y⟫ := h₂₁ y
            _ ≤ _ := by simpa
      · have : max ‖x‖ ‖y‖ ≤ ‖x‖ := by simp at h; simp; linarith
        calc _ ≤ c₁ * ‖x‖ ^ 2 := by gcongr; simp
            _ ≤ re ⟪x, x⟫ := h₁₁ x
            _ ≤ _ := by simpa
    · by_cases h : re ⟪x, x⟫ ≤ re ⟪y, y⟫
      · calc _ ≤ re ⟪y, y⟫ + re ⟪y, y⟫ := by simp [h]
            _ ≤ d₂ * ‖y‖ ^ 2 + d₂ * ‖y‖ ^ 2 := by gcongr <;> exact h₂₂ y
            _ ≤ _ := by ring_nf; gcongr <;> simp
      · have h : re ⟪y, y⟫ ≤ re ⟪x, x⟫ := by linarith
        calc _ ≤ re ⟪x, x⟫ + re ⟪x, x⟫ := by simp [h]
            _ ≤ d₁ * ‖x‖ ^ 2 + d₁ * ‖x‖ ^ 2 := by gcongr <;> exact h₁₂ x
            _ ≤ _ := by ring_nf; gcongr <;> simp

/-- The inner product on a pi type is the sum of the component inner products.

Mathlib has an `Inner` only on `WithLp 2 (ι → E)` and none on `ι → E`, so NumLean owns this one
(design rule 4), like `instInnerProd`. -/
instance instInnerPi {K ι E : Type*} [Fintype ι] [Inner K E] [AddCommMonoid K] :
    Inner K (ι → E) where
  inner x y := ∑ i, inner K (x i) (y i)

theorem inner_pi_def {𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι] [Inner 𝕜 E] (x y : ι → E) :
    inner 𝕜 x y = ∑ i, inner 𝕜 (x i) (y i) := rfl

open ComplexConjugate RCLike in
/-- `ι → E` with the pi `Inner` `instInnerPi` and Mathlib's sup norm is an `AdjointSpace` when `E`
is. -/
instance instAdjointSpacePi {ι : Type*} [Fintype ι] : AdjointSpace 𝕜 (ι → E) where
  conj_inner_symm x y := by
    simp only [inner_pi_def, map_sum, AdjointSpace.conj_inner_symm]
  re_inner_nonneg x := by
    rw [inner_pi_def, map_sum]
    exact Finset.sum_nonneg fun i _ => AdjointSpace.re_inner_nonneg (x i)
  add_left x y z := by
    simp only [inner_pi_def, Pi.add_apply, AdjointSpace.add_left, Finset.sum_add_distrib]
  smul_left x y r := by
    simp only [inner_pi_def, Pi.smul_apply, AdjointSpace.smul_left, Finset.mul_sum]
  definite x h := by
    rw [inner_pi_def] at h
    have hre : ∀ i, 0 ≤ re (inner 𝕜 (x i) (x i)) := fun i => AdjointSpace.re_inner_nonneg (x i)
    have h0 : ∑ i, re (inner 𝕜 (x i) (x i)) = 0 := by rw [← map_sum, h, map_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hre i).1 h0
    funext i
    have him : im (inner 𝕜 (x i) (x i)) = 0 := conj_eq_iff_im.1 (AdjointSpace.conj_inner_symm _ _)
    have : inner 𝕜 (x i) (x i) = 0 :=
      RCLike.ext (by simpa using hz i (Finset.mem_univ i)) (by simpa using him)
    exact AdjointSpace.definite _ this
  inner_top_equiv_norm := by
    obtain ⟨c, d, hc, hd, h⟩ := AdjointSpace.inner_top_equiv_norm (𝕜 := 𝕜) (E := E)
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine ⟨1, 1, one_pos, one_pos, fun x => ?_⟩
      simp [inner_pi_def, Subsingleton.elim x 0]
    · refine ⟨c, Fintype.card ι * d, hc, by positivity, fun x => ?_⟩
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι)
        Finset.univ_nonempty (fun i => ‖x i‖₊)
      have hxi : ‖x‖ = ‖x i‖ := by
        simp only [Pi.norm_def]
        rw [hi]
        simp
      have hj : ∀ j, ‖x j‖ ≤ ‖x i‖ := fun j => hxi ▸ norm_le_pi_norm x j
      have hre : ∀ j, 0 ≤ re (inner 𝕜 (x j) (x j)) := fun j => AdjointSpace.re_inner_nonneg (x j)
      rw [inner_pi_def, map_sum, hxi]
      constructor
      · exact (h (x i)).1.trans
          (Finset.single_le_sum (f := fun j => re (inner 𝕜 (x j) (x j)))
            (fun j _ => hre j) (Finset.mem_univ i))
      · calc ∑ j, re (inner 𝕜 (x j) (x j)) ≤ ∑ j, d * ‖x i‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => (h (x j)).2.trans ?_
              simp only [smul_eq_mul]
              gcongr
              exact hj j
          _ = _ := by simp [smul_eq_mul]; ring

/-- The product `requiv (rnorm x)` is `‖x‖₂` when it is on the components. -/
theorem requiv_rnorm_prod_eq_norm₂ {A B : Type _} [RNorm A ℝ] [RNorm B ℝ]
    [LawfulDataRNorm A] [LawfulDataRNorm B] [LawfulRNormOver ℝ A] [LawfulRNormOver ℝ B]
    [Inner 𝕜 A] [Inner 𝕜 B]
    (hA : ∀ a : A, LawfulDataRNorm.requiv (E := A) (RNorm.rnorm a) ^ 2 =
      RCLike.re (inner 𝕜 a a))
    (hB : ∀ b : B, LawfulDataRNorm.requiv (E := B) (RNorm.rnorm b) ^ 2 =
      RCLike.re (inner 𝕜 b b))
    (x : A × B) :
    LawfulDataRNorm.requiv (E := A × B) (RNorm.rnorm x) = norm₂ 𝕜 x := by
  have h := requiv_rnorm_prod_sq (𝕜 := 𝕜) hA hB x
  have hnn : 0 ≤ LawfulDataRNorm.requiv (E := A × B) (RNorm.rnorm x) := by
    rw [requiv_rnorm_prod (R := ℝ)]
    exact Real.sqrt_nonneg _
  rw [norm₂, ← h, Real.sqrt_sq hnn]

end Constructions

end NumLean
