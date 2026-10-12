module

public import Mathlib.Analysis.Normed.Group.Defs
public import NumLean.Interfaces.Algebra.RNorm

@[expose] public section

namespace NumLean

@[hierarchy_graph algebra_ops]
class NormedAddMonoidOps (R : outParam (Type u)) (E : Type v) extends RNorm E R,
    AddMonoidOps E

attribute [instance 200] NormedAddMonoidOps.toRNorm NormedAddMonoidOps.toAddMonoidOps

/-- Data layer of a norm with values in `R`: only the identification `requiv : R ≃ ℝ`.

No Mathlib class is a parent: the norm laws live in the `Lawful*` classes, stated on
`requiv (rnorm x)`, and Mathlib's `Norm`/`MetricSpace`/`NormedAddCommGroup` are built from them
by the scoped bridges in `NumLean.Bridge` (`‖x‖ := requiv (rnorm x)`,
`dist x y := requiv (rnorm (x - y))`). -/
@[hierarchy_graph algebra_lawful]
class LawfulDataRNorm {R : outParam (Type u)} (E : Type v) [RNorm E R] where
  requiv : R ≃ ℝ

@[hierarchy_graph algebra_lawful]
class LawfulDataNormedAddMonoidOps {R : outParam (Type u)} (E : Type v)
    [NormedAddMonoidOps R E] extends LawfulDataRNorm E

@[hierarchy_graph algebra_lawful]
class LawfulNormedAddMonoidOps {R : outParam (Type u)} (E : Type v)
    [NormedAddMonoidOps R E] [LawfulDataNormedAddMonoidOps E] : Prop extends
    LawfulAddMonoidOps E

@[hierarchy_graph algebra_ops]
class NormedMonoidOps (R : outParam (Type u)) (E : Type v) extends RNorm E R, MonoidOps E

attribute [instance 200] NormedMonoidOps.toRNorm NormedMonoidOps.toMonoidOps

@[hierarchy_graph algebra_lawful]
class LawfulDataNormedMonoidOps {R : outParam (Type u)} (E : Type v)
    [NormedMonoidOps R E] extends LawfulDataRNorm E

@[hierarchy_graph algebra_ops]
class LawfulNormedMonoidOps {R : outParam (Type u)} (E : Type v) [NormedMonoidOps R E]
    [LawfulDataNormedMonoidOps E] : Prop extends LawfulMonoidOps E

@[hierarchy_graph algebra_ops]
class NormedAddGroupOps (R : outParam (Type u)) (E : Type v) extends
    NormedAddMonoidOps R E, AddGroupOps E

attribute [instance 200] NormedAddGroupOps.toNormedAddMonoidOps NormedAddGroupOps.toAddGroupOps

@[hierarchy_graph algebra_lawful]
class LawfulDataNormedAddGroupOps {R : outParam (Type u)} (E : Type v)
    [NormedAddGroupOps R E] extends LawfulDataNormedAddMonoidOps E

@[hierarchy_graph algebra_lawful]
class LawfulNormedAddGroupOps {R : outParam (Type u)} (E : Type v)
    [NormedAddGroupOps R E] [LawfulDataNormedAddGroupOps E] : Prop extends
    LawfulAddGroupOps E where
  rnorm_zero : LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (0 : E)) = 0
  rnorm_neg : ∀ x : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (-x)) =
    LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x)
  rnorm_add_le : ∀ x y : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (x + y)) ≤
    LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x) +
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm y)
  eq_zero_of_rnorm_eq_zero : ∀ x : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x) = 0 → x = 0

@[hierarchy_graph algebra_ops]
class NormedGroupOps (R : outParam (Type u)) (E : Type v) extends NormedMonoidOps R E,
    GroupOps E

attribute [instance 200] NormedGroupOps.toNormedMonoidOps NormedGroupOps.toGroupOps

@[hierarchy_graph algebra_lawful]
class LawfulDataNormedGroupOps {R : outParam (Type u)} (E : Type v)
    [NormedGroupOps R E] extends LawfulDataNormedMonoidOps E

@[hierarchy_graph algebra_lawful]
class LawfulNormedGroupOps {R : outParam (Type u)} (E : Type v) [NormedGroupOps R E]
    [LawfulDataNormedGroupOps E] : Prop extends LawfulGroupOps E where
  rnorm_one' : LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (1 : E)) = 0
  rnorm_inv' : ∀ x : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x⁻¹) =
    LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x)
  rnorm_mul_le' : ∀ x y : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (x * y)) ≤
    LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x) +
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm y)
  eq_one_of_rnorm_eq_zero' : ∀ x : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x) = 0 → x = 1

end NumLean
