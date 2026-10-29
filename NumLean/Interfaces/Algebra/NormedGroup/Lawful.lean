module

public import Mathlib.Analysis.Normed.Group.Basic
public import NumLean.Interfaces.Algebra.NormedGroup.Basic

@[expose] public section

namespace NumLean

instance (priority := 50) instNormedAddMonoidOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : NormedAddMonoidOps ℝ E where
  rnorm x := ‖x‖
  nsmul := inst.nsmul

instance (priority := 50) instNormedAddGroupOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : NormedAddGroupOps ℝ E where
  rnorm x := ‖x‖
  zsmul := inst.zsmul

instance (priority := 50) instLawfulNormedAddGroupOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : LawfulNormedAddGroupOps E where
  rnorm_zero := norm_zero (E := E)
  rnorm_neg := norm_neg
  rnorm_add_le := norm_add_le
  eq_zero_of_rnorm_eq_zero _ h := norm_eq_zero.mp h

/-- On a Mathlib normed group the NumLean norm is the Mathlib norm, definitionally. -/
theorem norm_eq_toReal_rnorm {E : Type v} [NormedAddCommGroup E] (x : E) :
    ‖x‖ = toReal (RNorm.rnorm x) :=
  rfl

namespace Bridge

open Interfaces.Algebra

/-! The Mathlib norm and metric of a NumLean normed type are *defined* from `toReal ∘ rnorm`:
`‖x‖ := toReal (rnorm x)` and `dist x y := toReal (rnorm (x - y))`, the convention of Mathlib's `ℝ`,
so that the bridge reproduces `ℝ`'s instance by `rfl`. The metric is only reachable as a projection
of the bridged normed structures. -/

/-- Metric space of `dist x y := toReal (rnorm (x - y))`; used by the normed bridges. -/
@[reducible]
def metricSpaceOfRNorm {R E} [RNorm E R] [AddGroupOps E] [ToReal R]
    [LawfulNormedAddGroupOps E] : MetricSpace E where
  dist x y := toReal (RNorm.rnorm (x - y))
  dist_self x := by
    rw [sub_self]
    exact LawfulNormedAddGroupOps.rnorm_zero
  dist_comm x y := by
    rw [← LawfulNormedAddGroupOps.rnorm_neg (y - x), neg_sub]
  dist_triangle x y z := by
    rw [← sub_add_sub_cancel x y z]
    exact LawfulNormedAddGroupOps.rnorm_add_le _ _
  eq_of_dist_eq_zero {x y} h :=
    sub_eq_zero.mp (LawfulNormedAddGroupOps.eq_zero_of_rnorm_eq_zero _ h)

theorem rnorm_sub_eq_rnorm_neg_add {R E} [RNorm E R] [AddGroupOps E] [ToReal R]
    [LawfulNormedAddGroupOps E] (x y : E) :
    toReal (RNorm.rnorm (x - y)) =
      toReal (RNorm.rnorm (-x + y)) := by
  rw [← LawfulNormedAddGroupOps.rnorm_neg (x - y), neg_sub, sub_eq_neg_add]

scoped instance (priority := 30) instNormedAddCommGroupOfOps {R E} [RNorm E R] [AddGroupOps E]
    [ToReal R] [LawfulNormedAddGroupOps E] : NormedAddCommGroup E where
  norm x := toReal (RNorm.rnorm x)
  toMetricSpace := metricSpaceOfRNorm
  dist_eq := rnorm_sub_eq_rnorm_neg_add

end Bridge
end NumLean
