module

public import Mathlib.Analysis.Normed.Module.Basic
public import NumLean.Interfaces.Algebra.NormedField
public import NumLean.Algebra.Module
public import NumLean.Algebra.Bridge.Algebra
public import NumLean.Interfaces.ToReal

@[expose] public section

namespace NumLean

/-- The data of an algebra `A` over `R`: the action `R → A → A` and the algebra map `R → A`.
There is no norm in it; the norm laws are in `LawfulAlgebraOps`. -/
@[hierarchy_graph algebra_ops]
class AlgebraOps (R : Type u) (A : Type v) extends SMul R A where
  algebraMap : R → A

attribute [instance 200] AlgebraOps.toSMul

/-- The laws of a normed algebra `A` over a normed field `R`: the module laws of
`LawfulModuleOps`, the algebra-map laws and `‖r • x‖ ≤ ‖r‖ * ‖x‖`. -/
@[hierarchy_graph algebra_lawful]
class LawfulAlgebraOps {RR : outParam (Type u)} {RA : outParam (Type v)}
    (R : Type w) (A : Type x) [RNorm R RR] [FieldOps R] [RNorm A RA] [RingOps A]
    [AlgebraOps R A] [ToReal RR] [ToReal RA] : Prop extends LawfulModuleOps R A where
  algebraMap_zero : AlgebraOps.algebraMap (R := R) (A := A) 0 = 0
  algebraMap_one : AlgebraOps.algebraMap (R := R) (A := A) 1 = 1
  algebraMap_add : ∀ r s : R, AlgebraOps.algebraMap (R := R) (A := A) (r + s) =
    AlgebraOps.algebraMap r + AlgebraOps.algebraMap s
  algebraMap_mul : ∀ r s : R, AlgebraOps.algebraMap (R := R) (A := A) (r * s) =
    AlgebraOps.algebraMap r * AlgebraOps.algebraMap s
  smul_def : ∀ r : R, ∀ x : A, r • x = AlgebraOps.algebraMap (R := R) (A := A) r * x
  smul_commutes : ∀ r : R, ∀ x : A,
    AlgebraOps.algebraMap (R := R) (A := A) r * x =
      x * AlgebraOps.algebraMap (R := R) (A := A) r
  rnorm_smul_le : ∀ r : R, ∀ x : A, toReal (RNorm.rnorm (r • x)) ≤
    toReal (RNorm.rnorm r) * toReal (RNorm.rnorm x)

end NumLean
