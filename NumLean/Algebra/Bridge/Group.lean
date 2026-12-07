/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Group

/-!
# Mathlib bridge for the group operation classes

Connects Mathlib's additive and multiplicative monoid and group structures with the classes of
`NumLean/Algebra/Group.lean`: priority-50 instances Mathlib → `…Ops`, and scoped `Bridge.inst…OfOps`
instances `…Ops` → Mathlib.
-/

@[expose] public section

namespace NumLean

@[hierarchy_graph]
instance (priority := 50) instAddMonoidOpsOfAddCommMonoid {K : Type u}
    [inst : AddCommMonoid K] : AddMonoidOps K where
  nsmul := inst.nsmul

@[hierarchy_graph]
instance (priority := 50) instLawfulAddMonoidOpsOfAddCommMonoid {K : Type u}
    [inst : AddCommMonoid K] : LawfulAddMonoidOps K where
  add_assoc := inst.add_assoc
  zero_add := inst.zero_add
  add_zero := inst.add_zero
  nsmul_zero := inst.nsmul_zero
  nsmul_succ := inst.nsmul_succ
  add_comm := inst.add_comm

@[hierarchy_graph]
instance (priority := 50) instMonoidOpsOfCommMonoid {K : Type u} [inst : CommMonoid K] :
    MonoidOps K where
  npow := inst.npow

@[hierarchy_graph]
instance (priority := 50) instLawfulMonoidOpsOfCommMonoid {K : Type u} [inst : CommMonoid K] :
    LawfulMonoidOps K where
  mul_assoc := inst.mul_assoc
  one_mul := inst.one_mul
  mul_one := inst.mul_one
  npow_zero := inst.npow_zero
  npow_succ := inst.npow_succ
  mul_comm := inst.mul_comm

@[hierarchy_graph]
instance (priority := 50) instAddGroupOpsOfAddCommGroup {K : Type u}
    [inst : AddCommGroup K] : AddGroupOps K where
  nsmul := inst.nsmul
  zsmul := inst.zsmul

@[hierarchy_graph]
instance (priority := 50) instLawfulAddGroupOpsOfAddCommGroup {K : Type u}
    [inst : AddCommGroup K] : LawfulAddGroupOps K where
  toLawfulAddMonoidOps := instLawfulAddMonoidOpsOfAddCommMonoid (K := K)
  sub_eq_add_neg := inst.sub_eq_add_neg
  zsmul_zero := inst.zsmul_zero'
  zsmul_succ := inst.zsmul_succ'
  zsmul_neg := inst.zsmul_neg'
  neg_add_cancel := inst.neg_add_cancel

@[hierarchy_graph]
instance (priority := 50) instGroupOpsOfCommGroup {K : Type u} [inst : CommGroup K] :
    GroupOps K where
  npow := inst.npow
  zpow := inst.zpow

@[hierarchy_graph]
instance (priority := 50) instLawfulGroupOpsOfCommGroup {K : Type u} [inst : CommGroup K] :
    LawfulGroupOps K where
  toLawfulMonoidOps := instLawfulMonoidOpsOfCommMonoid (K := K)
  div_eq_mul_inv := inst.div_eq_mul_inv
  zpow_zero := inst.zpow_zero'
  zpow_succ := inst.zpow_succ'
  zpow_neg := inst.zpow_neg'
  inv_mul_cancel := inst.inv_mul_cancel


namespace Bridge


@[hierarchy_graph]
scoped instance (priority := 30) instAddCommMonoidOfOps {K : Type u} [inst : AddMonoidOps K]
    [LawfulAddMonoidOps K] : AddCommMonoid K where
  add_assoc := LawfulAddMonoidOps.add_assoc
  zero_add := LawfulAddMonoidOps.zero_add
  add_zero := LawfulAddMonoidOps.add_zero
  nsmul := inst.nsmul
  nsmul_zero := LawfulAddMonoidOps.nsmul_zero
  nsmul_succ := LawfulAddMonoidOps.nsmul_succ
  add_comm := LawfulAddMonoidOps.add_comm

@[hierarchy_graph]
scoped instance (priority := 30) instCommMonoidOfOps {K : Type u} [inst : MonoidOps K]
    [LawfulMonoidOps K] : CommMonoid K where
  mul_assoc := LawfulMonoidOps.mul_assoc
  one_mul := LawfulMonoidOps.one_mul
  mul_one := LawfulMonoidOps.mul_one
  npow := inst.npow
  npow_zero := LawfulMonoidOps.npow_zero
  npow_succ := LawfulMonoidOps.npow_succ
  mul_comm := LawfulMonoidOps.mul_comm

@[hierarchy_graph]
scoped instance (priority := 30) instAddCommGroupOfOps {K : Type u} [inst : AddGroupOps K]
    [LawfulAddGroupOps K] : AddCommGroup K where
  add_assoc := LawfulAddMonoidOps.add_assoc
  zero_add := LawfulAddMonoidOps.zero_add
  add_zero := LawfulAddMonoidOps.add_zero
  nsmul := inst.nsmul
  nsmul_zero := LawfulAddMonoidOps.nsmul_zero
  nsmul_succ := LawfulAddMonoidOps.nsmul_succ
  sub_eq_add_neg := LawfulAddGroupOps.sub_eq_add_neg
  zsmul := inst.zsmul
  zsmul_zero' := LawfulAddGroupOps.zsmul_zero
  zsmul_succ' := LawfulAddGroupOps.zsmul_succ
  zsmul_neg' := LawfulAddGroupOps.zsmul_neg
  neg_add_cancel := LawfulAddGroupOps.neg_add_cancel
  add_comm := LawfulAddMonoidOps.add_comm

@[hierarchy_graph]
scoped instance (priority := 30) instCommGroupOfOps {K : Type u} [inst : GroupOps K]
    [LawfulGroupOps K] : CommGroup K where
  mul_assoc := LawfulMonoidOps.mul_assoc
  one_mul := LawfulMonoidOps.one_mul
  mul_one := LawfulMonoidOps.mul_one
  npow := inst.npow
  npow_zero := LawfulMonoidOps.npow_zero
  npow_succ := LawfulMonoidOps.npow_succ
  div_eq_mul_inv := LawfulDivInvMonoidOps.div_eq_mul_inv
  zpow := inst.zpow
  zpow_zero' := LawfulDivInvMonoidOps.zpow_zero
  zpow_succ' := LawfulDivInvMonoidOps.zpow_succ
  zpow_neg' := LawfulDivInvMonoidOps.zpow_neg
  inv_mul_cancel := LawfulGroupOps.inv_mul_cancel
  mul_comm := LawfulMonoidOps.mul_comm

end Bridge
end NumLean
