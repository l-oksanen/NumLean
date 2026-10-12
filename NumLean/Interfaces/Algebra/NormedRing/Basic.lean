module

public import Mathlib.Analysis.Normed.Ring.Basic
public import NumLean.Interfaces.Algebra.NormedGroup
public import NumLean.Interfaces.Algebra.Ring

@[expose] public section

namespace NumLean

@[hierarchy_graph algebra_ops]
class NormedRingOps (R : outParam (Type u)) (K : Type v) extends
    NormedAddGroupOps R K, RingOps K

attribute [instance 200] NormedRingOps.toNormedAddGroupOps NormedRingOps.toRingOps

@[hierarchy_graph algebra_lawful]
class LawfulDataNormedRingOps {R : outParam (Type u)} (K : Type v)
    [NormedRingOps R K] extends LawfulDataNormedAddGroupOps K

@[hierarchy_graph algebra_lawful]
class LawfulNormedRingOps {R : outParam (Type u)} (K : Type v) [NormedRingOps R K]
    [LawfulDataNormedRingOps K] : Prop extends LawfulRingOps K where
  rnorm_zero : LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (0 : K)) = 0
  rnorm_neg : ∀ x : K, LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (-x)) =
    LawfulDataRNorm.requiv (E := K) (RNorm.rnorm x)
  rnorm_add_le : ∀ x y : K, LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (x + y)) ≤
    LawfulDataRNorm.requiv (E := K) (RNorm.rnorm x) +
      LawfulDataRNorm.requiv (E := K) (RNorm.rnorm y)
  eq_zero_of_rnorm_eq_zero : ∀ x : K, LawfulDataRNorm.requiv (E := K) (RNorm.rnorm x) = 0 → x = 0
  rnorm_mul_le : ∀ a b : K, LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (a * b)) ≤
    LawfulDataRNorm.requiv (E := K) (RNorm.rnorm a) *
      LawfulDataRNorm.requiv (E := K) (RNorm.rnorm b)

instance (priority := 50) [RNorm K R] [RingOps K] : NormedRingOps R K where

end NumLean
