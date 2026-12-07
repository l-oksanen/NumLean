/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Field
public import NumLean.Algebra.Bridge.Ring

/-!
# Mathlib bridge for the field operation classes

Connects Mathlib's `Field` and `DivisionRing` with the classes of `NumLean/Algebra/Field.lean`:
priority-50 instances Mathlib → `…Ops`, and scoped `Bridge.inst…OfOps` instances `…Ops` → Mathlib.
-/

@[expose] public section

namespace NumLean

@[hierarchy_graph]
instance (priority := 50) instFieldOpsOfField {K : Type u} [inst : _root_.Field K] :
    FieldOps K where
  nsmul := inst.nsmul
  npow := inst.npow
  zsmul := inst.zsmul
  zpow := inst.zpow
  nnqsmul := inst.nnqsmul
  qsmul := inst.qsmul

@[hierarchy_graph]
instance (priority := 50) instLawfulFieldOpsOfField {K : Type u} [inst : _root_.Field K] :
    LawfulFieldOps K where
  __ := instLawfulRingOpsOfCommRing (K := K)
  div_eq_mul_inv := inst.div_eq_mul_inv
  zpow_zero := inst.zpow_zero'
  zpow_succ := inst.zpow_succ'
  zpow_neg := inst.zpow_neg'
  exists_pair_ne := inst.exists_pair_ne
  mul_inv_cancel := inst.mul_inv_cancel
  inv_zero := inst.inv_zero
  nnratCast_def := inst.nnratCast_def
  nnqsmul_def := inst.nnqsmul_def
  ratCast_def := inst.ratCast_def
  qsmul_def := inst.qsmul_def


namespace Bridge


@[hierarchy_graph]
scoped instance (priority := 30) instFieldOfOps {K : Type u} [inst : FieldOps K]
    [LawfulFieldOps K] : _root_.Field K where
  mul_comm := LawfulMonoidOps.mul_comm
  div_eq_mul_inv := LawfulDivInvMonoidOps.div_eq_mul_inv
  zpow := inst.zpow
  zpow_zero' := LawfulDivInvMonoidOps.zpow_zero
  zpow_succ' := LawfulDivInvMonoidOps.zpow_succ
  zpow_neg' := LawfulDivInvMonoidOps.zpow_neg
  exists_pair_ne := LawfulFieldOps.exists_pair_ne
  mul_inv_cancel := LawfulFieldOps.mul_inv_cancel
  inv_zero := LawfulFieldOps.inv_zero
  nnratCast_def := LawfulFieldOps.nnratCast_def
  nnqsmul := inst.nnqsmul
  nnqsmul_def := LawfulFieldOps.nnqsmul_def
  ratCast_def := LawfulFieldOps.ratCast_def
  qsmul := inst.qsmul
  qsmul_def := LawfulFieldOps.qsmul_def

end Bridge
end NumLean
