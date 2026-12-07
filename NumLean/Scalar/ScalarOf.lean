/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.RCOps

/-!
# Marker classes for the scalar of a space

Tier 1. `ComplexOf R C`, `RealScalarOf X R` and `ComplexScalarOf X C` are fieldless classes that
say which real or complex scalar a type is a space over, so that solvers infer their scalar from
the space. The instances here are the scalars themselves (`RCOps R K`) and products; the instances
for tensors are in `NumLean/Tensor/Instances/ScalarOf.lean`. The operations class `RCOps` is in
`NumLean/Scalar/RCOps.lean`.

Code that is generic in a vector space `X` takes small mixins, one per operation it uses, and no bundle.
An ODE solver needs only the real action, so complex states work too:
`{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X] [RNorm X R]`. A Krylov method works
over a real or a complex scalar, and which one is a semantic choice: on `Complex64^[n]` an operator may be
only real-linear. So a real solver and a complex solver are separate declarations, and each infers its
scalar from `X`: `{X R} [RealScalarOf X R] [ROps R] [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]` and
`{X C} [ComplexScalarOf X C] [AddGroupOps X] [SMul C X] [Axpy C X] [Inner C X]`. After the scalar class come
the operations of the scalar that the solver uses (`[ROps R]`, `[Div C]`, `[SMul R X]`, …; see `gmresStep`
and `gmrescStep` in `Tests/Scalar/ScalarOf.lean`). The classes are fieldless `Prop` markers with the scalar
an `outParam`. A real space (`Float64^[n]`, `ℝ^[n]`, `Float64`) has no `ComplexScalarOf`, so a complex
solver does not apply to it. The consistency `ComplexScalarOf X C` and `RealScalarOf X R` imply
`ComplexOf R C` holds by construction of the instance set and is tested (`scalarsAgree` in
`Tests/Scalar/ScalarOf.lean`), not stated: as a lemma it would be vacuous (the classes are fieldless and
`ComplexOf R C` is always `⟨⟩`), and as an instance it would search `RealScalarOf ?X R` with `X` unknown.
-/

@[expose] public section

namespace NumLean

/-- `ComplexOf R C`: `C` is the complex scalar that goes with the real scalar `R`.

A marker class without fields: it makes `C` an output of `R`, while `RCOps R C` stays the
operations class. The intended binder pattern is `{C : Type} [ComplexOf R C] [RCOps R C]`, with
`ComplexOf` first so that it fixes `C`.

`RCOps (R : outParam _) K` determines `R` from `K` and never `K` from `R`; and since
`ROps R` extends `RCOps R R`, a search for `RCOps Float64 ?C` would even pick `C := Float64`.
Instances: `Float64`/`Complex64`, `Float32`/`Complex32`, `ℝ`/`ℂ`. -/
@[hierarchy_graph algebra_ops]
class ComplexOf (R : Type) (C : outParam Type) : Prop

/-- `RealScalarOf X R`: `R` is the real scalar of `X` seen as a real vector space.

A marker class without fields. Which scalar a solver works over is a semantic choice, not
something to infer from the type: on `X = Complex64^[n]` an operator `A : X → X` may be only
real-linear, and then the real solver (`gmres`) is the right one, while a complex-linear `A`
wants the complex one (`gmresc`, see `ComplexScalarOf`). So each solver names the class it needs
and infers its scalar from `X`: `{R : Type} [RealScalarOf X R] [Inner R X]`.

Instances: every real or complex scalar `K` with `RCOps R K` (`Float64`, `Complex64 ↦ Float64`,
`Float32`, `Complex32 ↦ Float32`, `ℝ`, `ℂ ↦ ℝ`, the generic scalar of a `RealModelOps R Rs`),
tensors over a storage scalar with a real scalar (`Tensor/Instances/ScalarOf.lean`, nested
tensors included) and products whose components agree on `R`. -/
@[hierarchy_graph algebra_ops]
class RealScalarOf (X : Type) (R : outParam Type) : Prop

/-- `ComplexScalarOf X C`: `C` is the complex scalar of `X` seen as a complex vector space.

A marker class without fields, the complex counterpart of `RealScalarOf`; the binder pattern of a
complex solver (`gmresc`) is `{C : Type} [ComplexScalarOf X C] [Inner C X]`. There are instances
only where `X` is complex: a real space (`Float64^[n]`, `ℝ^[n]`, `Float64`) has none, so a complex
solver does not apply to it. `RealScalarOf X R` and `ComplexScalarOf X C` together give
`ComplexOf R C`, by construction of the instances (checked in `Tests/Scalar/ScalarOf.lean`).

Instances: the complex scalars `C` (`Complex64`, `Complex32`, `ℂ`), tensors over a complex storage
scalar and products of complex components with the same `C`. -/
@[hierarchy_graph algebra_ops]
class ComplexScalarOf (X : Type) (C : outParam Type) : Prop

/-- Every real or complex scalar is its own space over its real scalar. -/
instance instRealScalarOfRCOps {R K : Type} [FieldOps R] [RCOps R K] : RealScalarOf K R := ⟨⟩

/-- A complex scalar is its own complex space. At a real `R`, `ComplexOf R _` yields another type,
so there is no instance at a real scalar. -/
instance instComplexScalarOfRCOps {R C : Type} [FieldOps R] [RCOps R C] [ComplexOf R C] :
    ComplexScalarOf C C := ⟨⟩

/-- Products over the same real scalar. Both components must agree. -/
instance instRealScalarOfProd {X Y R : Type} [RealScalarOf X R] [RealScalarOf Y R] :
    RealScalarOf (X × Y) R := ⟨⟩

/-- Products over the same complex scalar. Both components must agree. -/
instance instComplexScalarOfProd {X Y C : Type} [ComplexScalarOf X C] [ComplexScalarOf Y C] :
    ComplexScalarOf (X × Y) C := ⟨⟩

end NumLean
