module

public import Mathlib.Analysis.Normed.Ring.Basic
public import NumLean.Interfaces.Algebra.NormedGroup
public import NumLean.Algebra.Ring
public import NumLean.Algebra.Bridge.Ring
public import NumLean.Interfaces.ToReal

@[expose] public section

namespace NumLean

/-- The norm laws of a ring: the group tier `LawfulNormedAddGroupOps` plus submultiplicativity. -/
@[hierarchy_graph algebra_lawful]
class LawfulNormedRingOps {R : outParam (Type u)} (K : Type v) [RNorm K R] [RingOps K]
    [ToReal R] : Prop extends LawfulNormedAddGroupOps K, LawfulRingOps K where
  rnorm_mul_le : ∀ a b : K, toReal (RNorm.rnorm (a * b)) ≤
    toReal (RNorm.rnorm a) * toReal (RNorm.rnorm b)

end NumLean
