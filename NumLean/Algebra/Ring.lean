/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Defs
public import NumLean.Algebra.Group

/-!
# Ring operation classes

Tier 1. The `…Ops` classes carry the data and the laws of the data that hold for every instance,
floats included; the `Lawful…Ops` classes carry the laws that floats break (exact arithmetic).
The connections to Mathlib's ring structures are in `NumLean/Algebra/Bridge/Ring.lean`.
-/

@[expose] public section

namespace NumLean

-- Recovering primitive operations through distributivity is a very broad fallback. Keep it below
-- direct NumLean ops projections so `RingOps`/`SemiringOps` evidence is usable without detours.
attribute [instance 100]
  AddCommMagma.toAdd
  AddCommSemigroup.toAddCommMagma
  AddCommMonoid.toAddCommSemigroup
  MulZeroClass.toZero
  Distrib.toAdd Distrib.toMul

@[hierarchy_graph algebra_ops]
class SemiringOps (K : Type u) extends AddMonoidOps K, MonoidOps K, NatCast K

@[hierarchy_graph algebra_lawful]
class LawfulSemiringOps (K : Type u) [SemiringOps K] : Prop extends
    LawfulAddMonoidOps K, LawfulMonoidOps K where
  zero_mul : ∀ a : K, 0 * a = 0
  mul_zero : ∀ a : K, a * 0 = 0
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : K, (a + b) * c = a * c + b * c
  natCast_zero : (Nat.cast 0 : K) = 0
  natCast_succ : ∀ n : Nat, (Nat.cast (n + 1) : K) = Nat.cast n + 1

@[hierarchy_graph algebra_ops]
class RingOps (K : Type u) extends SemiringOps K, AddGroupOps K, IntCast K

@[hierarchy_graph algebra_lawful]
class LawfulRingOps (K : Type u) [RingOps K] : Prop extends
    LawfulSemiringOps K, LawfulAddGroupOps K where
  intCast_ofNat : ∀ n : Nat, (Int.cast (Int.ofNat n) : K) = Nat.cast n
  intCast_negSucc : ∀ n : Nat, (Int.cast (Int.negSucc n) : K) = -Nat.cast (n + 1)

end NumLean
