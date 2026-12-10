/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import NumLean.Algebra.Bridge.Field
public import NumLean.Algebra.Bridge.Ring
public import NumLean.Algebra.Normed

/-!
# Mathlib bridges for the normed classes

Connects Mathlib's `NormedAddCommGroup`, `NormedCommRing` and `NormedField` with the classes of
`NumLean/Algebra/Normed.lean`: priority-50 instances Mathlib → `…Ops`, and scoped
`Bridge.inst…OfOps` instances `…Ops` → Mathlib. The bridge for `NormedAlgebra` is in
`NumLean/Algebra/Bridge/Algebra.lean`.
-/

@[expose] public section

namespace NumLean

instance (priority := 50) instNormedAddMonoidOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : NormedAddMonoidOps ℝ E where
  rnormSq x := ‖x‖ ^ 2
  rnorm x := ‖x‖
  nsmul := inst.nsmul

instance (priority := 50) instNormedAddGroupOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : NormedAddGroupOps ℝ E where
  rnormSq x := ‖x‖ ^ 2
  rnorm x := ‖x‖
  zsmul := inst.zsmul

instance (priority := 50) instLawfulNormedAddGroupOpsOfNormedAddCommGroup {E : Type v}
    [inst : NormedAddCommGroup E] : LawfulNormedAddGroupOps E where
  rnorm_sq _ := rfl
  rnorm_zero := norm_zero (E := E)
  rnorm_neg := norm_neg
  rnorm_add_le := norm_add_le
  eq_zero_of_rnorm_eq_zero _ h := norm_eq_zero.mp h

instance (priority := 50) instLawfulNormedRingOpsOfNormedCommRing {K : Type v}
    [inst : NormedCommRing K] : LawfulNormedRingOps K where
  rnorm_mul_le := norm_mul_le

@[hierarchy_graph]
instance (priority := 50) instLawfulNormedFieldOpsOfNormedField {K : Type v}
    [inst : NormedField K] : LawfulNormedFieldOps K where
  rnorm_mul := norm_mul

namespace Bridge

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

scoped instance (priority := 30) instNormedCommRingOfOps {R K} [RNorm K R] [RingOps K]
    [ToReal R] [LawfulNormedRingOps K] : NormedCommRing K where
  norm x := toReal (RNorm.rnorm x)
  toMetricSpace := metricSpaceOfRNorm
  dist_eq := rnorm_sub_eq_rnorm_neg_add
  norm_mul_le := LawfulNormedRingOps.rnorm_mul_le
  mul_comm := LawfulMonoidOps.mul_comm

@[hierarchy_graph]
scoped instance (priority := 30) instNormedFieldOfOps {R K} [RNorm K R] [FieldOps K]
    [ToReal R] [LawfulNormedFieldOps K] : NormedField K where
  norm x := toReal (RNorm.rnorm x)
  toMetricSpace := metricSpaceOfRNorm
  dist_eq := rnorm_sub_eq_rnorm_neg_add
  norm_mul := LawfulNormedFieldOps.rnorm_mul

end Bridge
end NumLean
