module

public import NumLean.Interfaces.Algebra.NormedGroup.Lawful
public import NumLean.Interfaces.Algebra.RCLike.Basic
public import NumLean.Data.Prod.Algebra.Group
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

/-!
# Norm on a product

`rnorm` on `A × B` is the L2 combination `sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)` of the component norms, for
any real scalar `R` with `ROps R` (so `Float^[3] × Float^[2]` has a norm). `instRNormProd` is the
single place that writes it. The `Normed*Ops R (A × B)` instances have no fields: their `RNorm`
parent comes from `instRNormProd` and the algebra from the `Prod` instances of `Group.lean`.

Mathlib's `‖·‖` on `A × B` stays the max norm (design rule 5), so the two differ on products.
The Mathlib→Ops bridges (priority 50) applied to `Prod.normedAddCommGroup` give a max-norm
`NormedAddGroupOps ℝ (A × B)`. The default-priority instances below hide it from instance search;
it is still reachable as the term `instNormedAddGroupOpsOfNormedAddCommGroup (E := A × B)`.
-/

namespace NumLean

/- Component instances before `[ROps R]`: `R` is an `outParam` of `RNorm`, so it is fixed by the
components before the `ROps R` instance is searched. -/
instance instRNormProd {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] : RNorm (A × B) R where
  rnorm x :=
    let a := RNorm.rnorm x.1
    let b := RNorm.rnorm x.2
    ROps.sqrt (a * a + b * b)

theorem rnorm_prod_def {R A B : Type _} [RNorm A R] [RNorm B R] [ROps R] (x : A × B) :
    RNorm.rnorm x =
      ROps.sqrt (RNorm.rnorm x.1 * RNorm.rnorm x.1 + RNorm.rnorm x.2 * RNorm.rnorm x.2) := rfl

instance instNormedAddMonoidOpsProd {R A B : Type _} [NormedAddMonoidOps R A]
    [NormedAddMonoidOps R B] [ROps R] : NormedAddMonoidOps R (A × B) where

instance instNormedAddGroupOpsProd {R A B : Type _} [NormedAddGroupOps R A]
    [NormedAddGroupOps R B] [ROps R] : NormedAddGroupOps R (A × B) where

instance instNormedMonoidOpsProd {R A B : Type _} [NormedMonoidOps R A] [NormedMonoidOps R B]
    [ROps R] : NormedMonoidOps R (A × B) where

instance instNormedGroupOpsProd {R A B : Type _} [NormedGroupOps R A] [NormedGroupOps R B]
    [ROps R] : NormedGroupOps R (A × B) where

end NumLean
