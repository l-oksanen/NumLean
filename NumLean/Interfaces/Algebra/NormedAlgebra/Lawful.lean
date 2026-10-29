module

public import NumLean.Interfaces.Algebra.NormedAlgebra.Basic

@[expose] public section

namespace NumLean

@[hierarchy_graph]
instance (priority := 50) instAlgebraOpsOfNormedAlgebra {K : Type u} {A : Type v}
    [NormedField K] [SeminormedRing A] [inst : NormedAlgebra K A] : AlgebraOps K A where
  smul := inst.smul
  algebraMap := algebraMap K A

@[hierarchy_graph]
instance (priority := 50) instLawfulAlgebraOpsOfNormedAlgebra {K : Type u} {A : Type v}
    [instK : NormedField K] [instA : NormedCommRing A] [inst : NormedAlgebra K A] :
    LawfulAlgebraOps K A where
  algebraMap_zero := by
    change (algebraMap K A) 0 = 0
    exact map_zero (algebraMap K A)
  algebraMap_one := by
    change (algebraMap K A) 1 = 1
    exact map_one (algebraMap K A)
  algebraMap_add := by
    intro r s
    change (algebraMap K A) (r + s) = (algebraMap K A) r + (algebraMap K A) s
    exact map_add (algebraMap K A) r s
  algebraMap_mul := by
    intro r s
    change (algebraMap K A) (r * s) = (algebraMap K A) r * (algebraMap K A) s
    exact map_mul (algebraMap K A) r s
  smul_def := by
    intro r x
    change r • x = (algebraMap K A) r * x
    exact inst.smul_def' r x
  smul_commutes := by
    intro r x
    change (algebraMap K A) r * x = x * (algebraMap K A) r
    exact inst.commutes' r x
  rnorm_smul_le := inst.norm_smul_le

namespace Bridge

open Interfaces.Algebra

@[hierarchy_graph]
scoped instance (priority := 30) instAlgebraOfOps {RR RA R A}
    [RNorm R RR] [FieldOps R] [RNorm A RA] [RingOps A] [AlgebraOps R A]
    [ToReal RR] [LawfulNormedFieldOps R]
    [ToReal RA] [LawfulNormedRingOps A] [LawfulAlgebraOps R A] :
    Algebra R A where
  algebraMap :=
    { toFun := AlgebraOps.algebraMap (R := R) (A := A)
      map_one' := LawfulAlgebraOps.algebraMap_one
      map_mul' := LawfulAlgebraOps.algebraMap_mul
      map_zero' := LawfulAlgebraOps.algebraMap_zero
      map_add' := LawfulAlgebraOps.algebraMap_add }
  commutes' := LawfulAlgebraOps.smul_commutes
  smul_def' := LawfulAlgebraOps.smul_def

@[hierarchy_graph]
scoped instance (priority := 30) instNormedAlgebraOfOps {RR RA R A}
    [RNorm R RR] [FieldOps R] [RNorm A RA] [RingOps A] [AlgebraOps R A]
    [ToReal RR] [LawfulNormedFieldOps R]
    [ToReal RA] [LawfulNormedRingOps A] [LawfulAlgebraOps R A] :
    NormedAlgebra R A where
  norm_smul_le := LawfulAlgebraOps.rnorm_smul_le (RR := RR) (RA := RA)

end Bridge
end NumLean
