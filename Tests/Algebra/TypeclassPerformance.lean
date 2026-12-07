/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
Regression tests for typeclass searches that became expensive when scalar algebra instances are
imported together with the generic `Tensor` lawful group file.

These are intentionally small syntheses: if any of them needs a large search through the custom
normed hierarchy, the instance priorities/hierarchy should be fixed rather than raising the bounds.
-/

namespace NumLean.TypeclassPerformance

variable {K X I : Type} {Ks : Type} {nX nI : Nat}
variable [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [IndexType I nI]

section RingProjections

variable [Ring K]

set_option maxHeartbeats 1800 in
example : Add K := inferInstance

set_option maxHeartbeats 1800 in
example : Zero K := inferInstance

set_option maxHeartbeats 1800 in
example : One K := inferInstance

set_option maxHeartbeats 1800 in
example : SMul ℕ K := inferInstance


end RingProjections

section RingOpsProjections

variable [RingOps K]

set_option maxHeartbeats 1800 in
example : Add K := inferInstance

set_option maxHeartbeats 1800 in
example : Zero K := inferInstance

set_option maxHeartbeats 200 in
example : One K := inferInstance

set_option maxHeartbeats 1800 in
example : SMul ℕ K := inferInstance

end RingOpsProjections

section CommRingProjections

variable [CommRing K]

set_option maxHeartbeats 1600 in
example : Sub K := inferInstance

set_option maxHeartbeats 1600 in
example : Neg K := inferInstance

set_option maxHeartbeats 1600 in
example : IntCast K := inferInstance

end CommRingProjections

section NormedAddCommGroupProjections

variable [NormedAddCommGroup X]

set_option maxHeartbeats 600 in
example : Zero X := inferInstance

set_option maxHeartbeats 600 in
example : Add X := inferInstance

set_option maxHeartbeats 600 in
example : Sub X := inferInstance

set_option maxHeartbeats 600 in
example : Neg X := inferInstance

set_option maxHeartbeats 600 in
example : TopologicalSpace X := inferInstance

set_option maxHeartbeats 600 in
example : PseudoMetricSpace X := inferInstance

end NormedAddCommGroupProjections

section NormedAddGroupOpsProjections

variable [NormedAddGroupOps R X]

set_option maxHeartbeats 600 in
example : Zero X := inferInstance

set_option maxHeartbeats 600 in
example : Add X := inferInstance

set_option maxHeartbeats 600 in
example : Sub X := inferInstance

set_option maxHeartbeats 600 in
example : Neg X := inferInstance

end NormedAddGroupOpsProjections

section NormedAddGroupOpsBridgeProjections

/-! The operations carry no metric; it comes from the scoped bridge
(`Bridge.instNormedAddCommGroupOfOps`). -/

open scoped NumLean.Bridge

variable [NormedAddGroupOps R X] [ToReal R] [LawfulNormedAddGroupOps X]

set_option maxHeartbeats 600 in
example : TopologicalSpace X := inferInstance

set_option maxHeartbeats 600 in
example : PseudoMetricSpace X := inferInstance

end NormedAddGroupOpsBridgeProjections

section ModuleProjections

variable [Ring K] [AddCommMonoid X] [Module K X]

set_option maxHeartbeats 5000 in
example : SMul K X := inferInstance

set_option maxHeartbeats 6200 in
example : DistribSMul K X := inferInstance

set_option maxHeartbeats 6600 in
example : DistribMulAction K X := inferInstance

end ModuleProjections

section TensorInstances

variable [CommRing K] [Star K] [AddCommMonoid X] [Module K X]
variable [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
variable [HasFlatRepr.LawfulAddMonoidOps X Ks]

set_option maxHeartbeats 9200 in
example : AddCommMonoid (Tensor X I) := inferInstance

set_option maxHeartbeats 20000 in
example : Module K (Tensor X I) := inferInstance

end TensorInstances

section NormedTensorInstances

noncomputable section

-- The tensor norm needs a lawful NumLean real scalar and nothing on `X`.
variable [ROps K] [ToReal K] [LawfulROps K]
variable [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

set_option maxHeartbeats 20000 in
example : NormedAddCommGroup (Tensor X I) := inferInstance

set_option maxHeartbeats 20000 in
example : TopologicalSpace (Tensor X I) := inferInstance

set_option maxHeartbeats 20000 in
example : PseudoMetricSpace (Tensor X I) := inferInstance

end

end NormedTensorInstances

section ROpsFieldOps

/- `ROps R extends FieldOps R, RCOps R R`, and `RCOps R R` takes that `FieldOps R`: the two paths to
the arithmetic of `R` are one, so generic `[ROps R]` code has a single `+`. -/
variable {R : Type} [ROps R]

example (x y : R) : x + y = x + y := rfl

example : (ROps.toFieldOps : FieldOps R) = (inferInstance : FieldOps R) := rfl

example (x y : R) :
    @HAdd.hAdd R R R (@instHAdd R ROps.toFieldOps.toAdd) x y =
      @HAdd.hAdd R R R (@instHAdd R (RCOps.toFieldOps (R := R) (K := R)).toAdd) x y := by
  with_reducible_and_instances rfl

set_option maxHeartbeats 600 in
example : FieldOps R := inferInstance

set_option maxHeartbeats 600 in
example : Add R := inferInstance

end ROpsFieldOps

section RealModelOpsProjections

variable {R Rs} [RealModelOps R Rs]

set_option maxHeartbeats 1800 in
example : Add R := inferInstance

set_option maxHeartbeats 1800 in
example : Zero R := inferInstance

set_option maxHeartbeats 200 in
example : One R := inferInstance

set_option maxHeartbeats 1800 in
example : SMul R R := inferInstance

end RealModelOpsProjections


section RealModelProjections

variable {R Rs} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

set_option maxHeartbeats 1800 in
example : Add R := inferInstance

set_option maxHeartbeats 1800 in
example : Zero R := inferInstance

set_option maxHeartbeats 200 in
example : One R := inferInstance

set_option maxHeartbeats 1800 in
example : SMul R R := inferInstance

open scoped Bridge in
set_option maxHeartbeats 10000 in
noncomputable
example : NormedSpace R (Tensor R (Fin 10)) := inferInstance

open scoped Bridge in
set_option maxHeartbeats 3000 in
noncomputable
example : NormedAddGroup (Tensor R (Fin 10)) := inferInstance

end RealModelProjections



end NumLean.TypeclassPerformance
