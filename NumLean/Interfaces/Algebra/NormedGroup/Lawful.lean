module

public import Mathlib.Analysis.Normed.Group.Basic
public import NumLean.Interfaces.Algebra.NormedGroup.Basic

@[expose] public section

namespace NumLean

instance (priority := 50) instNormedAddMonoidOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : NormedAddMonoidOps ℝ E where
  rnorm x := ‖x‖
  nsmul := inst.nsmul

instance (priority := 50) instLawfulDataNormedAddMonoidOpsOfNormedAddCommGroup
    {E : Type v} [inst : NormedAddCommGroup E] : LawfulDataNormedAddMonoidOps E where
  requiv := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

instance (priority := 50) instLawfulNormedAddMonoidOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : LawfulNormedAddMonoidOps E where
  add_assoc := inst.add_assoc
  zero_add := inst.zero_add
  add_zero := inst.add_zero
  nsmul_zero := inst.nsmul_zero
  nsmul_succ := inst.nsmul_succ
  add_comm := inst.add_comm

instance (priority := 50) instNormedAddGroupOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : NormedAddGroupOps ℝ E where
  rnorm x := ‖x‖
  zsmul := inst.zsmul

instance (priority := 50) instLawfulDataNormedAddGroupOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : LawfulDataNormedAddGroupOps E where
  requiv := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

instance (priority := 50) instLawfulNormedAddGroupOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : LawfulNormedAddGroupOps E where
  add_assoc := inst.add_assoc
  zero_add := inst.zero_add
  add_zero := inst.add_zero
  nsmul_zero := inst.nsmul_zero
  nsmul_succ := inst.nsmul_succ
  add_comm := inst.add_comm
  sub_eq_add_neg := inst.sub_eq_add_neg
  zsmul_zero := inst.zsmul_zero'
  zsmul_succ := inst.zsmul_succ'
  zsmul_neg := inst.zsmul_neg'
  neg_add_cancel := inst.neg_add_cancel
  rnorm_zero := norm_zero (E := E)
  rnorm_neg := norm_neg
  rnorm_add_le := norm_add_le
  eq_zero_of_rnorm_eq_zero _ h := norm_eq_zero.mp h

instance (priority := 50) instNormedMonoidOpsOfNormedCommGroup {E : Type v}
    [inst : NormedCommGroup E] : NormedMonoidOps ℝ E where
  rnorm x := ‖x‖
  npow := inst.npow

instance (priority := 50) instLawfulDataNormedMonoidOpsOfNormedCommGroup {E : Type v}
    [inst : NormedCommGroup E] : LawfulDataNormedMonoidOps E where
  requiv := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

instance (priority := 50) instLawfulNormedMonoidOpsOfNormedCommGroup {E : Type v}
    [inst : NormedCommGroup E] : LawfulNormedMonoidOps E where
  mul_assoc := inst.mul_assoc
  one_mul := inst.one_mul
  mul_one := inst.mul_one
  npow_zero := inst.npow_zero
  npow_succ := inst.npow_succ
  mul_comm := inst.mul_comm

instance (priority := 50) instNormedGroupOpsOfNormedCommGroup {E : Type v}
    [inst : NormedCommGroup E] : NormedGroupOps ℝ E where
  rnorm x := ‖x‖
  zpow := inst.zpow

instance (priority := 50) instLawfulDataNormedGroupOpsOfNormedCommGroup {E : Type v}
    [inst : NormedCommGroup E] : LawfulDataNormedGroupOps E where
  requiv := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

instance (priority := 50) instLawfulNormedGroupOpsOfNormedCommGroup {E : Type v}
    [inst : NormedCommGroup E] : LawfulNormedGroupOps E where
  mul_assoc := inst.mul_assoc
  one_mul := inst.one_mul
  mul_one := inst.mul_one
  npow_zero := inst.npow_zero
  npow_succ := inst.npow_succ
  mul_comm := inst.mul_comm
  div_eq_mul_inv := inst.div_eq_mul_inv
  zpow_zero := inst.zpow_zero'
  zpow_succ := inst.zpow_succ'
  zpow_neg := inst.zpow_neg'
  inv_mul_cancel := inst.inv_mul_cancel
  rnorm_one' := norm_one' (E := E)
  rnorm_inv' := norm_inv'
  rnorm_mul_le' := norm_mul_le'
  eq_one_of_rnorm_eq_zero' _ h := norm_eq_zero'.mp h

/-- On a Mathlib normed group the NumLean norm is the Mathlib norm, definitionally. -/
theorem norm_eq_requiv_rnorm {E : Type v} [NormedAddCommGroup E] (x : E) :
    ‖x‖ = LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x) :=
  rfl

namespace Bridge

open Interfaces.Algebra

/-! The Mathlib norm and metric of a NumLean normed type are *defined* from `requiv ∘ rnorm`:
`‖x‖ := requiv (rnorm x)` and `dist x y := requiv (rnorm (x - y))` (`x / y` multiplicatively),
the convention of Mathlib's `ℝ`, so that the bridge reproduces `ℝ`'s instance by `rfl`. The
metric is only reachable as a projection of the bridged normed structures. -/

/-- Metric space of `dist x y := requiv (rnorm (x - y))`; used by the normed bridges. -/
@[reducible]
def metricSpaceOfRNorm {R E} [AddGroupOps E] [LawfulAddGroupOps E] [RNorm E R]
    [LawfulDataRNorm E]
    (rnorm_zero : LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (0 : E)) = 0)
    (rnorm_neg : ∀ x : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (-x)) =
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x))
    (rnorm_add_le : ∀ x y : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (x + y)) ≤
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x) +
        LawfulDataRNorm.requiv (E := E) (RNorm.rnorm y))
    (eq_zero_of_rnorm_eq_zero : ∀ x : E,
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x) = 0 → x = 0) :
    MetricSpace E where
  dist x y := LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (x - y))
  dist_self x := by
    rw [sub_self]
    exact rnorm_zero
  dist_comm x y := by
    rw [← rnorm_neg (y - x), neg_sub]
  dist_triangle x y z := by
    rw [← sub_add_sub_cancel x y z]
    exact rnorm_add_le _ _
  eq_of_dist_eq_zero {x y} h := sub_eq_zero.mp (eq_zero_of_rnorm_eq_zero _ h)

theorem rnorm_sub_eq_rnorm_neg_add {R E} [AddGroupOps E] [LawfulAddGroupOps E] [RNorm E R]
    [LawfulDataRNorm E]
    (rnorm_neg : ∀ x : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (-x)) =
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x)) (x y : E) :
    LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (x - y)) =
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (-x + y)) := by
  rw [← rnorm_neg (x - y), neg_sub, sub_eq_neg_add]

/-- Metric space of `dist x y := requiv (rnorm (x / y))`; used by `instNormedCommGroupOfOps`. -/
@[reducible]
def metricSpaceOfRNorm' {R E} [GroupOps E] [LawfulGroupOps E] [RNorm E R]
    [LawfulDataRNorm E]
    (rnorm_one' : LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (1 : E)) = 0)
    (rnorm_inv' : ∀ x : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x⁻¹) =
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x))
    (rnorm_mul_le' : ∀ x y : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (x * y)) ≤
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x) +
        LawfulDataRNorm.requiv (E := E) (RNorm.rnorm y))
    (eq_one_of_rnorm_eq_zero' : ∀ x : E,
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x) = 0 → x = 1) :
    MetricSpace E where
  dist x y := LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (x / y))
  dist_self x := by
    rw [div_self']
    exact rnorm_one'
  dist_comm x y := by
    rw [← rnorm_inv' (y / x), inv_div]
  dist_triangle x y z := by
    rw [← div_mul_div_cancel x y z]
    exact rnorm_mul_le' _ _
  eq_of_dist_eq_zero {x y} h := div_eq_one.mp (eq_one_of_rnorm_eq_zero' _ h)

theorem rnorm_div_eq_rnorm_inv_mul {R E} [GroupOps E] [LawfulGroupOps E] [RNorm E R]
    [LawfulDataRNorm E]
    (rnorm_inv' : ∀ x : E, LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x⁻¹) =
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x)) (x y : E) :
    LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (x / y)) =
      LawfulDataRNorm.requiv (E := E) (RNorm.rnorm (x⁻¹ * y)) := by
  rw [← rnorm_inv' (x / y), inv_div, div_eq_inv_mul]

scoped instance (priority := 30) instNormedAddCommGroupOfOps {R E} [NormedAddGroupOps R E]
    [LawfulDataNormedAddGroupOps E] [LawfulNormedAddGroupOps E] : NormedAddCommGroup E where
  norm x := LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x)
  toMetricSpace := metricSpaceOfRNorm LawfulNormedAddGroupOps.rnorm_zero
    LawfulNormedAddGroupOps.rnorm_neg LawfulNormedAddGroupOps.rnorm_add_le
    LawfulNormedAddGroupOps.eq_zero_of_rnorm_eq_zero
  dist_eq := rnorm_sub_eq_rnorm_neg_add LawfulNormedAddGroupOps.rnorm_neg

scoped instance (priority := 30) instNormedCommGroupOfOps {R E} [NormedGroupOps R E]
    [LawfulDataNormedGroupOps E] [LawfulNormedGroupOps E] : NormedCommGroup E where
  norm x := LawfulDataRNorm.requiv (E := E) (RNorm.rnorm x)
  toMetricSpace := metricSpaceOfRNorm' LawfulNormedGroupOps.rnorm_one'
    LawfulNormedGroupOps.rnorm_inv' LawfulNormedGroupOps.rnorm_mul_le'
    LawfulNormedGroupOps.eq_one_of_rnorm_eq_zero'
  dist_eq := rnorm_div_eq_rnorm_inv_mul LawfulNormedGroupOps.rnorm_inv'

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

end Bridge
end NumLean
