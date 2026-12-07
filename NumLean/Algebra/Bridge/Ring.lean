/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Ring
public import NumLean.Algebra.Bridge.Group

/-!
# Mathlib bridge for the ring operation classes

Connects Mathlib's semiring and ring structures with the classes of `NumLean/Algebra/Ring.lean`:
priority-50 instances Mathlib → `…Ops`, and scoped `Bridge.inst…OfOps` instances `…Ops` → Mathlib.
-/

@[expose] public section

namespace NumLean

@[hierarchy_graph]
instance (priority := 50) instSemiringOpsOfCommSemiring {K : Type u}
    [inst : CommSemiring K] : SemiringOps K where
  nsmul := inst.nsmul
  npow := inst.npow

@[hierarchy_graph]
instance (priority := 50) instLawfulSemiringOpsOfCommSemiring {K : Type u}
    [inst : CommSemiring K] : LawfulSemiringOps K where
  __ := instLawfulAddMonoidOpsOfAddCommMonoid (K := K)
  __ := instLawfulMonoidOpsOfCommMonoid (K := K)
  zero_mul := inst.zero_mul
  mul_zero := inst.mul_zero
  left_distrib := inst.left_distrib
  right_distrib := inst.right_distrib
  natCast_zero := inst.natCast_zero
  natCast_succ := inst.natCast_succ

@[hierarchy_graph]
instance (priority := 50) instRingOpsOfCommRing {K : Type u} [inst : CommRing K] : RingOps K where
  nsmul := inst.nsmul
  npow := inst.npow
  zsmul := inst.zsmul

@[hierarchy_graph]
instance (priority := 50) instLawfulRingOpsOfCommRing {K : Type u} [inst : CommRing K] :
    LawfulRingOps K where
  __ := instLawfulSemiringOpsOfCommSemiring (K := K)
  __ := instLawfulAddGroupOpsOfAddCommGroup (K := K)
  intCast_ofNat := inst.intCast_ofNat
  intCast_negSucc := inst.intCast_negSucc


namespace Bridge


@[hierarchy_graph]
scoped instance (priority := 30) instCommSemiringOfOps {K : Type u} [inst : SemiringOps K]
    [LawfulSemiringOps K] : CommSemiring K where
  add_assoc := LawfulAddMonoidOps.add_assoc
  zero_add := LawfulAddMonoidOps.zero_add
  add_zero := LawfulAddMonoidOps.add_zero
  nsmul := inst.nsmul
  nsmul_zero := LawfulAddMonoidOps.nsmul_zero
  nsmul_succ := LawfulAddMonoidOps.nsmul_succ
  add_comm := LawfulAddMonoidOps.add_comm
  mul_assoc := LawfulMonoidOps.mul_assoc
  one_mul := LawfulMonoidOps.one_mul
  mul_one := LawfulMonoidOps.mul_one
  npow := inst.npow
  npow_zero := LawfulMonoidOps.npow_zero
  npow_succ := LawfulMonoidOps.npow_succ
  zero_mul := LawfulSemiringOps.zero_mul
  mul_zero := LawfulSemiringOps.mul_zero
  left_distrib := LawfulSemiringOps.left_distrib
  right_distrib := LawfulSemiringOps.right_distrib
  natCast_zero := LawfulSemiringOps.natCast_zero
  natCast_succ := LawfulSemiringOps.natCast_succ
  mul_comm := LawfulMonoidOps.mul_comm

@[hierarchy_graph]
scoped instance (priority := 30) instCommRingOfOps {K : Type u} [inst : RingOps K]
    [LawfulRingOps K] : CommRing K where
  add_assoc := LawfulAddMonoidOps.add_assoc
  zero_add := LawfulAddMonoidOps.zero_add
  add_zero := LawfulAddMonoidOps.add_zero
  nsmul := inst.nsmul
  nsmul_zero := LawfulAddMonoidOps.nsmul_zero
  nsmul_succ := LawfulAddMonoidOps.nsmul_succ
  add_comm := LawfulAddMonoidOps.add_comm
  mul_assoc := LawfulMonoidOps.mul_assoc
  one_mul := LawfulMonoidOps.one_mul
  mul_one := LawfulMonoidOps.mul_one
  npow := inst.npow
  npow_zero := LawfulMonoidOps.npow_zero
  npow_succ := LawfulMonoidOps.npow_succ
  zero_mul := LawfulSemiringOps.zero_mul
  mul_zero := LawfulSemiringOps.mul_zero
  left_distrib := LawfulSemiringOps.left_distrib
  right_distrib := LawfulSemiringOps.right_distrib
  natCast_zero := LawfulSemiringOps.natCast_zero
  natCast_succ := LawfulSemiringOps.natCast_succ
  sub_eq_add_neg := LawfulRingOps.sub_eq_add_neg
  zsmul := inst.zsmul
  zsmul_zero' := LawfulRingOps.zsmul_zero
  zsmul_succ' := LawfulRingOps.zsmul_succ
  zsmul_neg' := LawfulRingOps.zsmul_neg
  neg_add_cancel := LawfulRingOps.neg_add_cancel
  intCast_ofNat := LawfulRingOps.intCast_ofNat
  intCast_negSucc := LawfulRingOps.intCast_negSucc
  mul_comm := LawfulMonoidOps.mul_comm

end Bridge
end NumLean
