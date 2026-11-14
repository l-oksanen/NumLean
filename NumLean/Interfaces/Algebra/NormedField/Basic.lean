module

public import Mathlib.Analysis.Normed.Field.Basic
public import NumLean.Interfaces.Algebra.NormedRing
public import NumLean.Algebra.Field
public import NumLean.Algebra.Bridge.Field
public import NumLean.Interfaces.ToReal

@[expose] public section

namespace NumLean

/-- The norm laws of a field: the ring tier `LawfulNormedRingOps` with a multiplicative norm. -/
@[hierarchy_graph algebra_lawful]
class LawfulNormedFieldOps {R : outParam (Type u)} (K : Type v) [RNorm K R] [FieldOps K]
    [ToReal R] : Prop extends LawfulNormedRingOps K, LawfulFieldOps K where
  rnorm_mul : ∀ a b : K, toReal (RNorm.rnorm (a * b)) =
    toReal (RNorm.rnorm a) * toReal (RNorm.rnorm b)

end NumLean
