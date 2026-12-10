/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import NumLean.Algebra.Field
public import NumLean.Algebra.Group
public import NumLean.Algebra.Module
public import NumLean.Algebra.Ring
public import NumLean.Mathlib.AdjointSpace.Basic
public import NumLean.Meta.HierarchyGraph
public import NumLean.Scalar.ToReal

/-!
# Normed operation classes

Tier 1. The real-valued norm `RNorm` and the laws that tie it to the algebraic structures. `RNorm K R`
is the data `‖x‖ : R` of a norm, with no axioms, and `R` is the type of norm values (`Float64` for
floats, `ℝ` for exact types). The laws are stated through `toReal`, so that rounded norms can
satisfy them to a tolerance in other files and exact ones literally.

* `LawfulRNorm` and `LawfulRNormInner`: `rnorm` is a continuous seminorm over `ℝ`, and it is the
  Hilbert norm of an inner product. Both are `Lawful…` classes because rounded norms break them.
  They live here and in `NormedLemmas.lean` apart from `Group`, `Ring`, `Field` and `Module`. `RNorm` is
  NumLean's computational Hilbert norm, decoupled from Mathlib's `Norm`: it is not derived from `Norm`, and
  `RNorm.ofNorm` is an opt-in `def`, not an instance. Floats have no `LawfulRNorm` instance, because
  rounded norms violate the laws. The instances are `Tensor.instLawfulRNorm` and
  `Tensor.instLawfulRNormInner` over an `[RCLike K]` storage scalar
  (`Tensor/Algebra/NormedRCLike.lean`), the product ones (`Algebra/Prod.lean`), the pi ones
  `instLawfulRNormPi`, `instLawfulRNormInnerPi` (`Algebra/Pi.lean`) and, for `LawfulRNorm`, the scalars
  `instLawfulRNormReal`, `instLawfulRNormComplex` (`Scalar/Real.lean`).
* `NormedAddMonoidOps`, `NormedAddGroupOps`: the data bundles `RNorm` with the group operations of
  `NumLean/Algebra/Group.lean`. `LawfulNormedAddGroupOps` has the norm laws of an additive group.
* `LawfulNormedRingOps` adds submultiplicativity, and `LawfulNormedFieldOps` multiplicativity.
* `AlgebraOps` is the data of an algebra (the action and the algebra map) and `LawfulAlgebraOps`
  its laws, including `‖r • x‖ ≤ ‖r‖ * ‖x‖`.

The lemmas on `LawfulRNorm` are in `NumLean/Algebra/NormedLemmas.lean`. The connections to
Mathlib's `NormedAddCommGroup`, `NormedCommRing`, `NormedField` and `NormedAlgebra` are in
`NumLean/Algebra/Bridge/Normed.lean` and `NumLean/Algebra/Bridge/Algebra.lean`.
-/

@[expose] public section

namespace NumLean

/-- The real-valued norm of `K` with values in `R`: the data of the squared norm `rnormSq x` and of
the norm `rnorm x` before any norm axioms. The laws, among them `toReal (rnorm x) ^ 2 =
toReal (rnormSq x)`, are in `LawfulRNorm` and the `Lawful…Ops` classes of the normed algebraic
structures.

`rnormSq` is the primitive: a tensor computes `rnormSq x = re ⟪x, x⟫` and `rnorm x =
sqrt (rnormSq x)`, a product adds the `rnormSq` of its components. `rnorm` is a field and not a
function of `rnormSq` so that an instance can compute it without squaring: the float scalars take
`abs`, the complex ones a hypot-style `abs`. The class cannot name a square root on `R`, so it has
no default and every instance gives both. -/
class RNorm (K : Type u) (R : outParam (Type v)) where
  /-- The squared norm `‖x‖₂²`. -/
  rnormSq : K → R
  /-- The norm `‖x‖₂`. -/
  rnorm : K → R

/-! ### Notation

`‖x‖₂` is `RNorm.rnorm x` and `‖x‖₂²` is `RNorm.rnormSq x`; `‖x‖₂[R]` and `‖x‖₂²[R]` give the value
type `R` (the `outParam` of `RNorm`) explicitly. The notation is global, not scoped: `RNorm` is the
norm of every NumLean type and of the code downstream, which would otherwise need `open NumLean` in
every file that states a norm, and Mathlib has no `‖x‖₂`. The first two have delaborators (from
`notation`), so goals print `‖x‖₂` and `‖x‖₂²`; the forms with `[R]` are input only and print as
`‖x‖₂`. The simp normal form of a squared norm is `‖x‖₂²` (`LawfulRNorm.rnorm_sq`,
`LawfulNormedAddGroupOps.rnorm_sq`). -/

@[inherit_doc RNorm.rnorm]
notation:max "‖" x "‖₂" => RNorm.rnorm x

@[inherit_doc RNorm.rnormSq]
notation:max "‖" x "‖₂²" => RNorm.rnormSq x

/-- `‖x‖₂[R]` is the norm `RNorm.rnorm x` with its value type `R` given. -/
syntax:max "‖" term "‖₂[" term "]" : term

/-- `‖x‖₂²[R]` is the squared norm `RNorm.rnormSq x` with its value type `R` given. -/
syntax:max "‖" term "‖₂²[" term "]" : term

macro_rules
  | `(‖$x‖₂[$R]) => `(RNorm.rnorm (R := $R) $x)
  | `(‖$x‖₂²[$R]) => `(RNorm.rnormSq (R := $R) $x)

attribute [hierarchy_graph algebra_lawful] AdjointSpace

/-- Opt-in (non-instance) `RNorm` from Mathlib's `Norm`. It is not an instance because `RNorm` is
NumLean's computational Hilbert norm, decoupled from Mathlib's `Norm`. -/
@[instance_reducible]
def RNorm.ofNorm (K : Type u) [Norm K] : RNorm K Real where
  rnormSq x := ‖x‖ ^ 2
  rnorm x := ‖x‖

/-- `RNorm.rnorm` is a continuous seminorm over `ℝ` whose square is `RNorm.rnormSq`: the
triangle inequality, absolute homogeneity and continuity.

It is a `Lawful*` class because rounded norms (`Float64`) violate these laws (laws that rounded arithmetic breaks go in a `Lawful*` class; naming convention in `docs/design/overview.md`), as
`LawfulAxpy` does for `Axpy`. The topology is a class parameter only for the continuity law.
The laws are stated on `rnorm` and not through Mathlib's `‖·‖` because the Mathlib norm on a
product `X × Y` is the max norm, while `instRNormProd` is the L2 norm.

Instances: `Tensor.instLawfulRNorm` covers every tensor over an `RCLike` storage scalar
(`ℝ^[I]`, `ℝ^[I, J]`, nested `Tensor (ℝ^[J]) I`, `ℂ^[I]`), in
`NumLean/Tensor/Algebra/NormedRCLike.lean`. `instLawfulRNormProd` covers products of lawful
components (the L2 `instRNormProd`), in `NumLean/Algebra/Prod.lean`, and `instLawfulRNormPi` functions
`ι → X` on a finite type (the L2 `instRNormPi`), in `NumLean/Algebra/Pi.lean`. `instLawfulRNormReal` and
`instLawfulRNormComplex` (`NumLean/Scalar/Real.lean`) cover `ℝ` and `ℂ`. Floats have no instance: rounded
norms break the laws. -/
@[hierarchy_graph algebra_lawful]
class LawfulRNorm (X : Type) [Add X] [SMul ℝ X] [TopologicalSpace X] [RNorm X ℝ] : Prop where
  rnorm_sq : ∀ v : X, ‖v‖₂ ^ 2 = ‖v‖₂²
  rnorm_add_le : ∀ u v : X, ‖u + v‖₂ ≤ ‖u‖₂ + ‖v‖₂
  rnorm_smul : ∀ (c : ℝ) (v : X), ‖c • v‖₂ = |c| * ‖v‖₂
  continuous_rnorm : Continuous (RNorm.rnorm : X → ℝ)

/-- The computable norm is the Hilbert norm of the inner product: `‖v‖₂² = re ⟪v, v⟫` and
`‖v‖₂ = norm₂ 𝕜 v` (`= √(re ⟪v, v⟫)`). A `Lawful*` class because rounded norms violate it (laws that rounded arithmetic breaks go in a `Lawful*` class; naming convention in `docs/design/overview.md`). It is
the assumption of SciLean's methods that use both norms (`newtonKrylov`, `minimize`).

Instances: `Tensor.instLawfulRNormInner`, in `NumLean/Tensor/Algebra/NormedRCLike.lean`, is
generic over an `[RCLike K]` storage scalar, so it covers `ℝ^[I]`, `ℝ^[I, J]`, nested real tensors
and also `ℂ^[I]`. `instLawfulRNormInnerProd`, in `NumLean/Algebra/Prod.lean`, covers products of
lawful components, and `instLawfulRNormInnerPi`, in `NumLean/Algebra/Pi.lean`, functions on a finite
type with lawful values. Floats have no instance: rounded norms break the law. -/
@[hierarchy_graph algebra_lawful]
class LawfulRNormInner (𝕜 : Type) (X : Type) [RCLike 𝕜] [Inner 𝕜 X] [RNorm X ℝ] : Prop where
  rnormSq_eq_re_inner : ∀ v : X, ‖v‖₂² = RCLike.re (inner 𝕜 v v)
  rnorm_eq_norm₂ : ∀ v : X, ‖v‖₂ = norm₂ 𝕜 v

attribute [simp] LawfulRNorm.rnorm_sq

/-- The data of a normed additive monoid: an `RNorm` and the `AddMonoidOps` operations. -/
@[hierarchy_graph algebra_ops]
class NormedAddMonoidOps (R : outParam (Type u)) (E : Type v) extends RNorm E R,
    AddMonoidOps E

attribute [instance 200] NormedAddMonoidOps.toRNorm NormedAddMonoidOps.toAddMonoidOps

/-- The data of a normed additive group: `NormedAddMonoidOps` and `AddGroupOps`. -/
@[hierarchy_graph algebra_ops]
class NormedAddGroupOps (R : outParam (Type u)) (E : Type v) extends
    NormedAddMonoidOps R E, AddGroupOps E

attribute [instance 200] NormedAddGroupOps.toNormedAddMonoidOps NormedAddGroupOps.toAddGroupOps

/-- The laws of a norm `RNorm E R` on an additive group, `rnorm` the square root of `rnormSq`, stated on the unbundled ops so that the
ring and field tiers over `[RNorm K R] [RingOps K]` can extend it. The bundle `NormedAddGroupOps`
is the binder shorthand `[RNorm E R] [AddGroupOps E]`. -/
@[hierarchy_graph algebra_lawful]
class LawfulNormedAddGroupOps {R : outParam (Type u)} (E : Type v)
    [RNorm E R] [AddGroupOps E] [ToReal R] : Prop extends
    LawfulAddGroupOps E where
  rnorm_sq : ∀ x : E, toReal ‖x‖₂ ^ 2 = toReal ‖x‖₂²
  rnorm_zero : toReal ‖(0 : E)‖₂ = 0
  rnorm_neg : ∀ x : E, toReal ‖-x‖₂ =
    toReal ‖x‖₂
  rnorm_add_le : ∀ x y : E, toReal ‖x + y‖₂ ≤
    toReal ‖x‖₂ + toReal ‖y‖₂
  eq_zero_of_rnorm_eq_zero : ∀ x : E, toReal ‖x‖₂ = 0 → x = 0

attribute [simp] LawfulNormedAddGroupOps.rnorm_sq

/-- The norm laws of a ring: the group tier `LawfulNormedAddGroupOps` plus submultiplicativity. -/
@[hierarchy_graph algebra_lawful]
class LawfulNormedRingOps {R : outParam (Type u)} (K : Type v) [RNorm K R] [RingOps K]
    [ToReal R] : Prop extends LawfulNormedAddGroupOps K, LawfulRingOps K where
  rnorm_mul_le : ∀ a b : K, toReal ‖a * b‖₂ ≤
    toReal ‖a‖₂ * toReal ‖b‖₂

/-- The norm laws of a field: the ring tier `LawfulNormedRingOps` with a multiplicative norm. -/
@[hierarchy_graph algebra_lawful]
class LawfulNormedFieldOps {R : outParam (Type u)} (K : Type v) [RNorm K R] [FieldOps K]
    [ToReal R] : Prop extends LawfulNormedRingOps K, LawfulFieldOps K where
  rnorm_mul : ∀ a b : K, toReal ‖a * b‖₂ =
    toReal ‖a‖₂ * toReal ‖b‖₂

/-- The data of an algebra `A` over `R`: the action `R → A → A` and the algebra map `R → A`.
There is no norm in it; the norm laws are in `LawfulAlgebraOps`. -/
@[hierarchy_graph algebra_ops]
class AlgebraOps (R : Type u) (A : Type v) extends SMul R A where
  algebraMap : R → A

attribute [instance 200] AlgebraOps.toSMul

/-- The laws of a normed algebra `A` over a normed field `R`: the module laws of
`LawfulModuleOps`, the algebra-map laws and `‖r • x‖ ≤ ‖r‖ * ‖x‖`. -/
@[hierarchy_graph algebra_lawful]
class LawfulAlgebraOps {RR : outParam (Type u)} {RA : outParam (Type v)}
    (R : Type w) (A : Type x) [RNorm R RR] [FieldOps R] [RNorm A RA] [RingOps A]
    [AlgebraOps R A] [ToReal RR] [ToReal RA] : Prop extends LawfulModuleOps R A where
  algebraMap_zero : AlgebraOps.algebraMap (R := R) (A := A) 0 = 0
  algebraMap_one : AlgebraOps.algebraMap (R := R) (A := A) 1 = 1
  algebraMap_add : ∀ r s : R, AlgebraOps.algebraMap (R := R) (A := A) (r + s) =
    AlgebraOps.algebraMap r + AlgebraOps.algebraMap s
  algebraMap_mul : ∀ r s : R, AlgebraOps.algebraMap (R := R) (A := A) (r * s) =
    AlgebraOps.algebraMap r * AlgebraOps.algebraMap s
  smul_def : ∀ r : R, ∀ x : A, r • x = AlgebraOps.algebraMap (R := R) (A := A) r * x
  smul_commutes : ∀ r : R, ∀ x : A,
    AlgebraOps.algebraMap (R := R) (A := A) r * x =
      x * AlgebraOps.algebraMap (R := R) (A := A) r
  rnorm_smul_le : ∀ r : R, ∀ x : A, toReal ‖r • x‖₂ ≤
    toReal ‖r‖₂ * toReal ‖x‖₂

end NumLean
