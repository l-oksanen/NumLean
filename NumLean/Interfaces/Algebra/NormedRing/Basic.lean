module

public import Mathlib.Analysis.Normed.Ring.Basic
public import NumLean.Interfaces.Algebra.NormedGroup
public import NumLean.Interfaces.Algebra.Ring
public import NumLean.Interfaces.ToReal

@[expose] public section

namespace NumLean

@[hierarchy_graph algebra_ops]
class NormedRingOps (R : outParam (Type u)) (K : Type v) extends
    NormedAddGroupOps R K, RingOps K

attribute [instance 200] NormedRingOps.toNormedAddGroupOps NormedRingOps.toRingOps

@[hierarchy_graph algebra_lawful]
class LawfulNormedRingOps {R : outParam (Type u)} (K : Type v) [NormedRingOps R K]
    [ToReal R] : Prop extends LawfulRingOps K where
  rnorm_zero : toReal (RNorm.rnorm (0 : K)) = 0
  rnorm_neg : ∀ x : K, toReal (RNorm.rnorm (-x)) =
    toReal (RNorm.rnorm x)
  rnorm_add_le : ∀ x y : K, toReal (RNorm.rnorm (x + y)) ≤
    toReal (RNorm.rnorm x) +
      toReal (RNorm.rnorm y)
  eq_zero_of_rnorm_eq_zero : ∀ x : K, toReal (RNorm.rnorm x) = 0 → x = 0
  rnorm_mul_le : ∀ a b : K, toReal (RNorm.rnorm (a * b)) ≤
    toReal (RNorm.rnorm a) *
      toReal (RNorm.rnorm b)

instance (priority := 50) [RNorm K R] [RingOps K] : NormedRingOps R K where

end NumLean
