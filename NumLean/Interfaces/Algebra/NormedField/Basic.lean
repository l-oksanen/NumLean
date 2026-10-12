module

public import Mathlib.Analysis.Normed.Field.Basic
public import NumLean.Interfaces.Algebra.NormedRing
public import NumLean.Interfaces.Algebra.Field

@[expose] public section

namespace NumLean

@[hierarchy_graph algebra_ops]
class NormedFieldOps (R : outParam (Type u)) (K : Type v) extends
    NormedRingOps R K, FieldOps K

attribute [instance 200] NormedFieldOps.toNormedRingOps NormedFieldOps.toFieldOps

@[hierarchy_graph algebra_lawful]
class LawfulDataNormedFieldOps {R : outParam (Type u)} (K : Type v)
    [NormedFieldOps R K] extends LawfulDataNormedRingOps K

@[hierarchy_graph algebra_lawful]
class LawfulNormedFieldOps {R : outParam (Type u)} (K : Type v) [NormedFieldOps R K]
    [LawfulDataNormedFieldOps K] : Prop extends LawfulFieldOps K where
  rnorm_zero : LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (0 : K)) = 0
  rnorm_neg : ∀ x : K, LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (-x)) =
    LawfulDataRNorm.requiv (E := K) (RNorm.rnorm x)
  rnorm_add_le : ∀ x y : K, LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (x + y)) ≤
    LawfulDataRNorm.requiv (E := K) (RNorm.rnorm x) +
      LawfulDataRNorm.requiv (E := K) (RNorm.rnorm y)
  eq_zero_of_rnorm_eq_zero : ∀ x : K, LawfulDataRNorm.requiv (E := K) (RNorm.rnorm x) = 0 → x = 0
  rnorm_mul : ∀ a b : K, LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (a * b)) =
    LawfulDataRNorm.requiv (E := K) (RNorm.rnorm a) *
      LawfulDataRNorm.requiv (E := K) (RNorm.rnorm b)

instance (priority := 50) [RNorm K R] [FieldOps K] : NormedFieldOps R K where

end NumLean
