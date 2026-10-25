module

public import NumLean.Interfaces.Algebra.NormedRing.Basic

@[expose] public section

namespace NumLean

instance (priority := 50) instLawfulNormedRingOpsOfNormedCommRing {K : Type v}
    [inst : NormedCommRing K] : LawfulNormedRingOps K where
  rnorm_mul_le := norm_mul_le

namespace Bridge

open Interfaces.Algebra

scoped instance (priority := 30) instNormedCommRingOfOps {R K} [RNorm K R] [RingOps K]
    [ToReal R] [LawfulNormedRingOps K] : NormedCommRing K where
  norm x := toReal (RNorm.rnorm x)
  toMetricSpace := metricSpaceOfRNorm
  dist_eq := rnorm_sub_eq_rnorm_neg_add
  norm_mul_le := LawfulNormedRingOps.rnorm_mul_le
  mul_comm := NumLean.Interfaces.Algebra.LawfulMonoidOps.mul_comm

end Bridge
end NumLean
