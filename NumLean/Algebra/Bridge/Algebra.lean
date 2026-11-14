module

public import Mathlib.Algebra.Module.Basic
public import NumLean.Algebra.Bridge.Ring
public import NumLean.Algebra.Module

/-!
# Mathlib bridge for the module classes

Connects Mathlib's `Module` with `LawfulModuleOps` of `NumLean/Algebra/Module.lean`, in both
directions: `instLawfulModuleOpsOfModule` and the scoped `Bridge.instModuleOfOps`.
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

end Bridge

end NumLean
