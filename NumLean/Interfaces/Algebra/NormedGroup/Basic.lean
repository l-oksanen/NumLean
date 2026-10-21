module

public import Mathlib.Analysis.Normed.Group.Defs
public import NumLean.Interfaces.Algebra.RNorm
public import NumLean.Interfaces.ToReal

@[expose] public section

namespace NumLean

@[hierarchy_graph algebra_ops]
class NormedAddMonoidOps (R : outParam (Type u)) (E : Type v) extends RNorm E R,
    AddMonoidOps E

attribute [instance 200] NormedAddMonoidOps.toRNorm NormedAddMonoidOps.toAddMonoidOps

@[hierarchy_graph algebra_lawful]
class LawfulNormedAddMonoidOps {R : outParam (Type u)} (E : Type v)
    [NormedAddMonoidOps R E] : Prop extends
    LawfulAddMonoidOps E

@[hierarchy_graph algebra_ops]
class NormedMonoidOps (R : outParam (Type u)) (E : Type v) extends RNorm E R, MonoidOps E

attribute [instance 200] NormedMonoidOps.toRNorm NormedMonoidOps.toMonoidOps

@[hierarchy_graph algebra_ops]
class LawfulNormedMonoidOps {R : outParam (Type u)} (E : Type v) [NormedMonoidOps R E] : Prop extends
    LawfulMonoidOps E

@[hierarchy_graph algebra_ops]
class NormedAddGroupOps (R : outParam (Type u)) (E : Type v) extends
    NormedAddMonoidOps R E, AddGroupOps E

attribute [instance 200] NormedAddGroupOps.toNormedAddMonoidOps NormedAddGroupOps.toAddGroupOps

@[hierarchy_graph algebra_lawful]
class LawfulNormedAddGroupOps {R : outParam (Type u)} (E : Type v)
    [NormedAddGroupOps R E] [ToReal R] : Prop extends
    LawfulAddGroupOps E where
  rnorm_zero : toReal (RNorm.rnorm (0 : E)) = 0
  rnorm_neg : ∀ x : E, toReal (RNorm.rnorm (-x)) =
    toReal (RNorm.rnorm x)
  rnorm_add_le : ∀ x y : E, toReal (RNorm.rnorm (x + y)) ≤
    toReal (RNorm.rnorm x) + toReal (RNorm.rnorm y)
  eq_zero_of_rnorm_eq_zero : ∀ x : E, toReal (RNorm.rnorm x) = 0 → x = 0

@[hierarchy_graph algebra_ops]
class NormedGroupOps (R : outParam (Type u)) (E : Type v) extends NormedMonoidOps R E,
    GroupOps E

attribute [instance 200] NormedGroupOps.toNormedMonoidOps NormedGroupOps.toGroupOps

@[hierarchy_graph algebra_lawful]
class LawfulNormedGroupOps {R : outParam (Type u)} (E : Type v) [NormedGroupOps R E]
    [ToReal R] : Prop extends LawfulGroupOps E where
  rnorm_one' : toReal (RNorm.rnorm (1 : E)) = 0
  rnorm_inv' : ∀ x : E, toReal (RNorm.rnorm x⁻¹) =
    toReal (RNorm.rnorm x)
  rnorm_mul_le' : ∀ x y : E, toReal (RNorm.rnorm (x * y)) ≤
    toReal (RNorm.rnorm x) + toReal (RNorm.rnorm y)
  eq_one_of_rnorm_eq_zero' : ∀ x : E, toReal (RNorm.rnorm x) = 0 → x = 1

end NumLean
