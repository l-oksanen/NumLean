module

public import NumLean.Interfaces.Algebra.NormedField.Basic

@[expose] public section

namespace NumLean

@[hierarchy_graph]
instance (priority := 50) instLawfulNormedFieldOpsOfNormedField {K : Type v}
    [inst : NormedField K] : LawfulNormedFieldOps K where
  rnorm_mul := norm_mul

namespace Bridge

open Interfaces.Algebra

@[hierarchy_graph]
scoped instance (priority := 30) instNormedFieldOfOps {R K} [RNorm K R] [FieldOps K]
    [ToReal R] [LawfulNormedFieldOps K] : NormedField K where
  norm x := toReal (RNorm.rnorm x)
  toMetricSpace := metricSpaceOfRNorm
  dist_eq := rnorm_sub_eq_rnorm_neg_add
  norm_mul := LawfulNormedFieldOps.rnorm_mul

end Bridge
end NumLean
