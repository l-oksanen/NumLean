module

public import NumLean

@[expose] public section

/-!
Round-trip and defeq checks for the bridges between the `Ops` classes and Mathlib's structures.

`NumLean.Bridge` builds the Mathlib structure (`AddCommMonoid`, `CommRing`, `NormedField`,
`RCLike`, ...) from a lawful `Ops` instance. Each section checks that bridging a Mathlib instance
through the `Ops` classes and back returns the original at the transparency the library promises.
The defeq checks for `ℝ` itself are in `Tests/RNormBridge.lean`.
-/

namespace NumLean.Tests.BridgeRoundTrip

universe u v

/-! ## Group

`Group/Lawful.lean`: the group bridges return the original Mathlib instance. -/

section Group

open NumLean.Bridge NumLean.Interfaces.Algebra

example {K : Type u} [inst : AddCommMonoid K] :
    (instAddCommMonoidOfOps : AddCommMonoid K) = inst :=
  rfl

example {K : Type u} [inst : CommMonoid K] :
    (instCommMonoidOfOps : CommMonoid K) = inst :=
  rfl

example {K : Type u} [inst : AddCommGroup K] :
    (instAddCommGroupOfOps : AddCommGroup K) = inst :=
  rfl

example {K : Type u} [inst : CommGroup K] :
    (instCommGroupOfOps : CommGroup K) = inst :=
  rfl

end Group

/-! ## Ring

`Ring/Lawful.lean`: the ring bridges return the original Mathlib instance. -/

section Ring

open NumLean.Bridge NumLean.Interfaces.Algebra

example {K : Type u} [inst : CommSemiring K] :
    (instCommSemiringOfOps : CommSemiring K) = inst :=
  rfl

example {K : Type u} [inst : CommRing K] :
    (instCommRingOfOps : CommRing K) = inst :=
  rfl

end Ring

/-! ## Field

`Field/Lawful.lean`: the field bridge returns the original Mathlib instance. -/

section Field

open NumLean.Bridge NumLean.Interfaces.Algebra

example {K : Type u} [inst : _root_.Field K] :
    (instFieldOfOps : _root_.Field K) = inst :=
  rfl

end Field

/-! ## NormedGroup

`NormedGroup/Lawful.lean`: the norm and the algebra of the normed group bridges come back. -/

section NormedGroup

open NumLean.Bridge NumLean.Interfaces.Algebra

-- Round trips. The metric is rebuilt from the norm, so for an arbitrary Mathlib normed group only
-- the norm and the algebra come back definitionally; for `ℝ` the whole structure does (see
-- `Tests/RNormBridge.lean`).
example {E : Type v} [inst : NormedAddCommGroup E] :
    (instNormedAddCommGroupOfOps (R := ℝ) : NormedAddCommGroup E).toNorm = inst.toNorm :=
  rfl

example {E : Type v} [inst : NormedAddCommGroup E] :
    (instNormedAddCommGroupOfOps (R := ℝ) : NormedAddCommGroup E).toAddCommGroup =
      inst.toAddCommGroup :=
  rfl

example {E : Type v} [inst : NormedCommGroup E] :
    (instNormedCommGroupOfOps (R := ℝ) : NormedCommGroup E).toNorm = inst.toNorm :=
  rfl

example {E : Type v} [inst : NormedCommGroup E] :
    (instNormedCommGroupOfOps (R := ℝ) : NormedCommGroup E).toCommGroup = inst.toCommGroup :=
  rfl

end NormedGroup

/-! ## NormedRing

`NormedRing/Lawful.lean`: the norm and the ring of the normed ring bridge come back. -/

section NormedRing

open NumLean.Bridge NumLean.Interfaces.Algebra

-- Round trip: the metric is rebuilt from the norm (see `instNormedAddCommGroupOfOps`).
example {K : Type v} [inst : NormedCommRing K] :
    (instNormedCommRingOfOps (R := ℝ) : NormedCommRing K).toNorm = inst.toNorm :=
  rfl

example {K : Type v} [inst : NormedCommRing K] :
    (instNormedCommRingOfOps (R := ℝ) : NormedCommRing K).toRing = inst.toRing :=
  rfl

end NormedRing

/-! ## NormedField

`NormedField/Lawful.lean`: the norm and the field of the normed field bridge come back. -/

section NormedField

open NumLean.Bridge NumLean.Interfaces.Algebra

-- Round trip: the metric is rebuilt from the norm (see `instNormedAddCommGroupOfOps`).
example {K : Type v} [inst : NormedField K] :
    (instNormedFieldOfOps (R := ℝ) : NormedField K).toNorm = inst.toNorm :=
  rfl

example {K : Type v} [inst : NormedField K] :
    (instNormedFieldOfOps (R := ℝ) : NormedField K).toField = inst.toField :=
  rfl

end NormedField

/-! ## NormedAlgebra

`NormedAlgebra/Lawful.lean`: the algebra of the normed algebra bridge comes back. -/

section NormedAlgebra

open NumLean.Bridge NumLean.Interfaces.Algebra

example {K : Type u} {A : Type v} [instK : NormedField K] [instA : NormedCommRing A]
    [inst : NormedAlgebra K A] :
    (instAlgebraOfOps (RR := ℝ) (RA := ℝ) : Algebra K A) = inst.toAlgebra :=
  rfl

-- `NormedAlgebra K A` itself mentions the bridged `NormedField K`, whose metric is rebuilt from
-- the norm, so the round trip is checked on the underlying algebra.
example {K : Type u} {A : Type v} [instK : NormedField K] [instA : NormedCommRing A]
    [inst : NormedAlgebra K A] :
    (instNormedAlgebraOfOps (RR := ℝ) (RA := ℝ) (R := K) (A := A)).toAlgebra = inst.toAlgebra :=
  rfl

end NormedAlgebra

/-! ## Module

`Module/Lawful.lean`: the module bridge returns the original Mathlib instance. -/

section Module

open NumLean.Bridge NumLean.Interfaces.Algebra

example {K : Type u} {X : Type v} [instK : CommSemiring K] [instX : AddCommMonoid X]
    [inst : Module K X] : (instModuleOfOps : Module K X) = inst :=
  rfl

end Module

/-! ## ToReal

`ToReal.lean`: the `ToReal ℝ` instance is the identity at instance transparency. -/

section ToReal

example (x : ℝ) : toReal x = x := by with_reducible_and_instances rfl

end ToReal

/-! ## RCLike

`RCLike/Lawful.lean`: `rclikeOfRCOps` and `inferRCLike`. -/

section RCLike

-- Round trip: the metric is rebuilt from the norm (see `Bridge.instNormedAddCommGroupOfOps`), so
-- for an arbitrary `RCLike K` only the norm and the algebra come back definitionally; for `ℝ` the
-- whole structure does (below).
example {K : Type v} [inst : RCLike K] : (rclikeOfRCOps K).toNorm = inst.toNorm :=
  rfl

example {K : Type v} [inst : RCLike K] : (rclikeOfRCOps K).toField = inst.toField :=
  rfl

example {K : Type v} [inst : RCLike K] : (rclikeOfRCOps K).re = inst.re :=
  rfl

noncomputable example [ROps ℝ] [LawfulROps ℝ] : RCLike ℝ := by
  infer_instance

noncomputable example {R : Type u} [ROps R] [ToReal R] [LawfulROps R] : RCLike R :=
  inferRCLike R

-- `ToReal.ofReal` is the identity on `ℝ`, so `inferRCLike ℝ` is Mathlib's `RCLike ℝ`.
example : inferRCLike ℝ = (inferInstance : RCLike ℝ) := by
  with_reducible_and_instances rfl

end RCLike

/-! ## Prod

`Data/Prod/Algebra/{Group,Ring}.lean`: the bridged structures on `A × B` agree with Mathlib's product instances. -/

section Prod

example {A B : Type _} [AddCommMonoid A] [AddCommMonoid B] :
    (NumLean.Bridge.instAddCommMonoidOfOps : AddCommMonoid (A × B)) =
      (inferInstance : AddCommMonoid (A × B)) := by with_reducible_and_instances rfl

example {A B : Type _} [CommMonoid A] [CommMonoid B] :
    (NumLean.Bridge.instCommMonoidOfOps : CommMonoid (A × B)) =
      (inferInstance : CommMonoid (A × B)) := by with_reducible_and_instances rfl

example {A B : Type _} [AddCommGroup A] [AddCommGroup B] :
    (NumLean.Bridge.instAddCommGroupOfOps : AddCommGroup (A × B)) =
      (inferInstance : AddCommGroup (A × B)) := by with_reducible_and_instances rfl

example {A B : Type _} [CommGroup A] [CommGroup B] :
    (NumLean.Bridge.instCommGroupOfOps : CommGroup (A × B)) =
      (inferInstance : CommGroup (A × B)) := by with_reducible_and_instances rfl

example {A B : Type _} [CommSemiring A] [CommSemiring B] :
    (NumLean.Bridge.instCommSemiringOfOps : CommSemiring (A × B)) =
      (inferInstance : CommSemiring (A × B)) := by with_reducible_and_instances rfl

example {A B : Type _} [CommRing A] [CommRing B] :
    (NumLean.Bridge.instCommRingOfOps : CommRing (A × B)) = (inferInstance : CommRing (A × B)) := by
  with_reducible_and_instances rfl

end Prod

end NumLean.Tests.BridgeRoundTrip
