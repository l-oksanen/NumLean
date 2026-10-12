module

public import NumLean.Interfaces.Algebra.NormedRing.Basic

@[expose] public section

namespace NumLean

instance (priority := 50) instNormedRingOpsOfNormedCommRing {K : Type v}
    [inst : NormedCommRing K] : NormedRingOps ℝ K where
  rnorm x := ‖x‖
  zsmul := inst.zsmul
  intCast := inst.intCast

instance (priority := 50) instLawfulDataNormedRingOpsOfNormedCommRing {K : Type v}
    [inst : NormedCommRing K] : LawfulDataNormedRingOps K where
  requiv := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

instance (priority := 50) instLawfulNormedRingOpsOfNormedCommRing {K : Type v}
    [inst : NormedCommRing K] : LawfulNormedRingOps K where
  add_assoc := inst.add_assoc
  zero_add := inst.zero_add
  add_zero := inst.add_zero
  nsmul_zero := inst.nsmul_zero
  nsmul_succ := inst.nsmul_succ
  add_comm := inst.add_comm
  mul_assoc := inst.mul_assoc
  one_mul := inst.one_mul
  mul_one := inst.mul_one
  npow_zero := inst.npow_zero
  npow_succ := inst.npow_succ
  mul_comm := inst.mul_comm
  zero_mul := inst.zero_mul
  mul_zero := inst.mul_zero
  left_distrib := inst.left_distrib
  right_distrib := inst.right_distrib
  natCast_zero := inst.natCast_zero
  natCast_succ := inst.natCast_succ
  sub_eq_add_neg := inst.sub_eq_add_neg
  zsmul_zero := inst.zsmul_zero'
  zsmul_succ := inst.zsmul_succ'
  zsmul_neg := inst.zsmul_neg'
  neg_add_cancel := inst.neg_add_cancel
  intCast_ofNat := inst.intCast_ofNat
  intCast_negSucc := inst.intCast_negSucc
  rnorm_zero := norm_zero (E := K)
  rnorm_neg := norm_neg
  rnorm_add_le := norm_add_le
  eq_zero_of_rnorm_eq_zero _ h := norm_eq_zero.mp h
  rnorm_mul_le := norm_mul_le

namespace Bridge

open Interfaces.Algebra

scoped instance (priority := 30) instNormedCommRingOfOps {R K} [NormedRingOps R K]
    [LawfulDataNormedRingOps K] [LawfulNormedRingOps K] : NormedCommRing K where
  norm x := LawfulDataRNorm.requiv (E := K) (RNorm.rnorm x)
  toMetricSpace := metricSpaceOfRNorm LawfulNormedRingOps.rnorm_zero
    LawfulNormedRingOps.rnorm_neg LawfulNormedRingOps.rnorm_add_le
    LawfulNormedRingOps.eq_zero_of_rnorm_eq_zero
  dist_eq := rnorm_sub_eq_rnorm_neg_add LawfulNormedRingOps.rnorm_neg
  norm_mul_le := LawfulNormedRingOps.rnorm_mul_le
  mul_comm := NumLean.Interfaces.Algebra.LawfulMonoidOps.mul_comm

-- Round trip: the metric is rebuilt from the norm (see `instNormedAddCommGroupOfOps`).
example {K : Type v} [inst : NormedCommRing K] :
    (instNormedCommRingOfOps (R := ℝ) : NormedCommRing K).toNorm = inst.toNorm :=
  rfl

example {K : Type v} [inst : NormedCommRing K] :
    (instNormedCommRingOfOps (R := ℝ) : NormedCommRing K).toRing = inst.toRing :=
  rfl

end Bridge
end NumLean
