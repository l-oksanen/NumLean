module

public import Mathlib.Analysis.Normed.Group.Defs
public import NumLean.Interfaces.Algebra
public import NumLean.Interfaces.ToReal

@[expose] public section

namespace NumLean

@[hierarchy_graph algebra_ops]
class NormedAddMonoidOps (R : outParam (Type u)) (E : Type v) extends RNorm E R,
    AddMonoidOps E

attribute [instance 200] NormedAddMonoidOps.toRNorm NormedAddMonoidOps.toAddMonoidOps

@[hierarchy_graph algebra_ops]
class NormedAddGroupOps (R : outParam (Type u)) (E : Type v) extends
    NormedAddMonoidOps R E, AddGroupOps E

attribute [instance 200] NormedAddGroupOps.toNormedAddMonoidOps NormedAddGroupOps.toAddGroupOps

/-- The laws of a norm `RNorm E R` on an additive group, stated on the unbundled ops so that the
ring and field tiers over `[RNorm K R] [RingOps K]` can extend it. The bundle `NormedAddGroupOps`
is the binder shorthand `[RNorm E R] [AddGroupOps E]`. -/
@[hierarchy_graph algebra_lawful]
class LawfulNormedAddGroupOps {R : outParam (Type u)} (E : Type v)
    [RNorm E R] [AddGroupOps E] [ToReal R] : Prop extends
    LawfulAddGroupOps E where
  rnorm_zero : toReal (RNorm.rnorm (0 : E)) = 0
  rnorm_neg : ∀ x : E, toReal (RNorm.rnorm (-x)) =
    toReal (RNorm.rnorm x)
  rnorm_add_le : ∀ x y : E, toReal (RNorm.rnorm (x + y)) ≤
    toReal (RNorm.rnorm x) + toReal (RNorm.rnorm y)
  eq_zero_of_rnorm_eq_zero : ∀ x : E, toReal (RNorm.rnorm x) = 0 → x = 0

end NumLean
