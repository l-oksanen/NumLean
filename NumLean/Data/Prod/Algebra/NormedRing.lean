module

public import NumLean.Interfaces.Algebra.NormedRing.Lawful
public import NumLean.Data.Prod.Algebra.NormedGroup
public import NumLean.Data.Prod.Algebra.Ring
public import Mathlib.Analysis.Normed.Ring.Basic

@[expose] public section

namespace NumLean

/- An explicit default-priority instance: without it, `NormedRingOps ℝ (ℝ × ℝ)` would depend on
the order of two priority-50 candidates, the generic L2 one and the max one from
`instNormedRingOpsOfNormedCommRing`. The law `rnorm_mul_le` holds for the L2 norm:
`|a₁b₁|² + |a₂b₂|² ≤ (|a₁|² + |a₂|²)(|b₁|² + |b₂|²)`. -/
instance instNormedRingOpsProd {R A B : Type _} [NormedRingOps R A] [NormedRingOps R B]
    [ROps R] : NormedRingOps R (A × B) where

end NumLean
