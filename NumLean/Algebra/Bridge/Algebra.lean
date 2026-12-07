/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import NumLean.Algebra.Bridge.Normed
public import NumLean.Algebra.Bridge.Ring
public import NumLean.Algebra.Module
public import NumLean.Algebra.Normed

/-!
# Mathlib bridge for the module and algebra classes

Connects Mathlib's `Module` with `LawfulModuleOps` of `NumLean/Algebra/Module.lean`, in both
directions: `instLawfulModuleOpsOfModule` and the scoped `Bridge.instModuleOfOps`. Likewise
Mathlib's `NormedAlgebra` with `AlgebraOps` and `LawfulAlgebraOps` of
`NumLean/Algebra/Normed.lean`: `instAlgebraOpsOfNormedAlgebra`,
`instLawfulAlgebraOpsOfNormedAlgebra` and the scoped `Bridge.instAlgebraOfOps`,
`Bridge.instNormedAlgebraOfOps`.
-/

@[expose] public section

namespace NumLean

instance (priority := 100) instLawfulModuleOpsOfModule {K : Type u} {X : Type v}
    [CommSemiring K] [AddCommMonoid X] [Module K X] : LawfulModuleOps K X where
  one_smul := one_smul K
  mul_smul := mul_smul
  smul_zero := smul_zero
  smul_add := smul_add
  add_smul := add_smul
  zero_smul := zero_smul K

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

scoped instance (priority := 50) instModuleOfOps {K : Type u} {X : Type v}
    [SemiringOps K] [LawfulSemiringOps K] [AddMonoidOps X] [LawfulAddMonoidOps X]
    [SMul K X] [LawfulModuleOps K X] : Module K X where
  one_smul := LawfulModuleOps.one_smul
  mul_smul := LawfulModuleOps.mul_smul
  smul_zero := LawfulModuleOps.smul_zero
  smul_add := LawfulModuleOps.smul_add
  add_smul := LawfulModuleOps.add_smul
  zero_smul := LawfulModuleOps.zero_smul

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
