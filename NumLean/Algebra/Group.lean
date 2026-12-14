/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Defs
public import NumLean.Meta.HierarchyGraph

/-!
# Group operation classes

Tier 1. `AddMonoidOps`, `MonoidOps`, `AddGroupOps` and `GroupOps` carry the data and the laws of
the data that hold for every instance, floats included. `LawfulAddMonoidOps`, `LawfulMonoidOps`,
`LawfulAddGroupOps`, `LawfulDivInvMonoidOps` and `LawfulGroupOps` carry the laws that floats break.
`LawfulSmallPow` is a law that floats keep: the order in which `x ^ 2` and `x ^ 3` multiply.
The connections to Mathlib's group structures are in `NumLean/Algebra/Bridge/Group.lean`.
-/

@[expose] public section

namespace NumLean

-- These are broad fallback routes to primitive operations. Keep them below direct NumLean ops
-- projections so existing `AddMonoidOps`/`AddGroupOps` evidence is not bypassed.
attribute [instance 100] AddZero.toZero NegZeroClass.toZero

@[hierarchy_graph algebra_ops]
class AddMonoidOps (K : Type u) extends Add K, Zero K where
  nsmul : Nat → K → K

instance [inst : AddMonoidOps K] : SMul Nat K := ⟨inst.nsmul⟩

@[hierarchy_graph algebra_lawful]
class LawfulAddMonoidOps (K : Type u) [AddMonoidOps K] : Prop where
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  zero_add : ∀ a : K, 0 + a = a
  add_zero : ∀ a : K, a + 0 = a
  nsmul_zero : ∀ x : K, AddMonoidOps.nsmul 0 x = 0
  nsmul_succ : ∀ (n : Nat) (x : K), AddMonoidOps.nsmul (n + 1) x =
    AddMonoidOps.nsmul n x + x
  add_comm : ∀ a b : K, a + b = b + a

@[hierarchy_graph algebra_ops]
class MonoidOps (K : Type u) extends Mul K, One K where
  npow : Nat → K → K

instance [inst : MonoidOps K] : NatPow K := ⟨fun x n => inst.npow n x⟩

@[hierarchy_graph algebra_lawful]
class LawfulMonoidOps (K : Type u) [MonoidOps K] : Prop where
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  one_mul : ∀ a : K, 1 * a = a
  mul_one : ∀ a : K, a * 1 = a
  npow_zero : ∀ x : K, MonoidOps.npow 0 x = 1
  npow_succ : ∀ (n : Nat) (x : K), MonoidOps.npow (n + 1) x =
    MonoidOps.npow n x * x
  mul_comm : ∀ a b : K, a * b = b * a

/-- **The square and the cube are the products they compute**, `x ^ 2 = x * x` and `x ^ 3 = x * x * x`: equalities
of the computed values, in this order of the multiplications, not up to rounding. They hold at every scalar: at the
floats because the implementation of `npow` chooses these products (`Float64.powNat`), in an exact algebra by its
laws (`LawfulSmallPow.of_lawfulMonoidOps`). `LawfulRoundingROps` and `LawfulRoundingRCOps` extend this class, so a
generic proof about rounding rewrites `x ^ 2` with `LawfulSmallPow.npow_two`. There is no law for `n ≥ 4`, where the
floats call the C library's `pow`. -/
@[hierarchy_graph algebra_lawful]
class LawfulSmallPow (K : Type u) [MonoidOps K] : Prop where
  npow_two : ∀ x : K, x ^ 2 = x * x
  npow_three : ∀ x : K, x ^ 3 = x * x * x

/-- The laws of a monoid give the small powers. A theorem, not an instance: the lawful scalars have the instance
through their rounding classes. -/
theorem LawfulSmallPow.of_lawfulMonoidOps {K : Type u} [MonoidOps K] [LawfulMonoidOps K] : LawfulSmallPow K := by
  have h2 (x : K) : MonoidOps.npow 2 x = x * x := by
    rw [LawfulMonoidOps.npow_succ, LawfulMonoidOps.npow_succ, LawfulMonoidOps.npow_zero, LawfulMonoidOps.one_mul]
  exact ⟨h2, fun x => (LawfulMonoidOps.npow_succ 2 x).trans (congrArg (· * x) (h2 x))⟩

@[hierarchy_graph algebra_ops]
class AddGroupOps (K : Type u) extends AddMonoidOps K, Sub K, Neg K where
  zsmul : Int → K → K

instance [inst : AddGroupOps K] : SMul Int K := ⟨inst.zsmul⟩

@[hierarchy_graph algebra_lawful]
class LawfulAddGroupOps (K : Type u) [AddGroupOps K] : Prop extends LawfulAddMonoidOps K where
  sub_eq_add_neg : ∀ a b : K, a - b = a + -b
  zsmul_zero : ∀ a : K, AddGroupOps.zsmul 0 a = 0
  zsmul_succ : ∀ (n : Nat) (a : K), AddGroupOps.zsmul (Int.ofNat n.succ) a =
    AddGroupOps.zsmul (Int.ofNat n) a + a
  zsmul_neg : ∀ (n : Nat) (a : K), AddGroupOps.zsmul (Int.negSucc n) a =
    -AddGroupOps.zsmul (Int.ofNat n.succ) a
  neg_add_cancel : ∀ a : K, -a + a = 0

@[hierarchy_graph algebra_ops]
class GroupOps (K : Type u) extends MonoidOps K, Div K, Inv K where
  zpow : Int → K → K

instance [inst : GroupOps K] : Pow K Int := ⟨fun x n => inst.zpow n x⟩

/-- Mathlib's `DivInvMonoid` analogue: the division, inverse and `zpow` laws without
`inv_mul_cancel`, which is false in a field at `0`, so fields can extend it. -/
@[hierarchy_graph algebra_lawful]
class LawfulDivInvMonoidOps (K : Type u) [GroupOps K] : Prop extends LawfulMonoidOps K where
  div_eq_mul_inv : ∀ a b : K, a / b = a * b⁻¹
  zpow_zero : ∀ a : K, GroupOps.zpow 0 a = 1
  zpow_succ : ∀ (n : Nat) (a : K), GroupOps.zpow (Int.ofNat n.succ) a =
    GroupOps.zpow (Int.ofNat n) a * a
  zpow_neg : ∀ (n : Nat) (a : K), GroupOps.zpow (Int.negSucc n) a =
    (GroupOps.zpow (Int.ofNat n.succ) a)⁻¹

@[hierarchy_graph algebra_lawful]
class LawfulGroupOps (K : Type u) [GroupOps K] : Prop extends LawfulDivInvMonoidOps K where
  inv_mul_cancel : ∀ a : K, a⁻¹ * a = 1

end NumLean
