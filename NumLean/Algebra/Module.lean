/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Group
public import NumLean.Meta.HierarchyGraph

/-!
# Module and fused `axpy` classes

Tier 1. There is no separate `ModuleOps` class: the computational operation for a module action is
exactly `SMul K X`. `LawfulModuleOps` records the laws of that action; `Axpy` is the fused
`a • x + y` (data only) and `LawfulAxpy` states what it computes.
The Mathlib `Module` bridges are in `NumLean/Algebra/Bridge/Algebra.lean`.

The operations of a vector space `X` are mixins, one instance per (operation, scalar, type). The ones that
depend on the scalar are `SMul K X`, `Axpy K X` and `Inner K X`; the ones that do not are `AddGroupOps X` and
`RNorm X R`, where `R`, the real scalar, is an `outParam`. There is no further bundled data class.

There is no `VectorSpaceOps` (normed-module) class that bundles the operations of a vector space. A bundle,
including a `class abbrev`, is an ordinary structure class whose parent projections are instances, and the
scalar is not determined by `AddGroupOps X`: with `[VSOps Float64 X] [VSOps Complex64 X]` in scope,
`AddGroupOps X` is found through `VSOps ?K X` from whichever hypothesis comes first, and the
overlapping-instances linter times out on the loop between the constructor and its projections. The
mixins avoid this: each hypothesis names its scalar, and the scalar-independent ones carry none (see
`NumLean/Scalar/ScalarOf.lean`).
-/

@[expose] public section

namespace NumLean

class LawfulModuleOps (K : Type u) (X : Type v) [One K] [Mul K] [Zero K] [Add K]
    [AddMonoidOps X] [SMul K X] : Prop where
  one_smul : ∀ x : X, (1 : K) • x = x
  mul_smul : ∀ (r s : K) (x : X), (r * s) • x = r • s • x
  smul_zero : ∀ r : K, r • (0 : X) = 0
  smul_add : ∀ (r : K) (x y : X), r • (x + y) = r • x + r • y
  add_smul : ∀ (r s : K) (x : X), (r + s) • x = r • x + s • x
  zero_smul : ∀ x : X, (0 : K) • x = 0

/-- Fused `a • x + y`. Data only; `LawfulAxpy` states what it computes.

There is deliberately no instance parameter and no global default instance: a default
`a • x + y` would be a non-defeq data diamond with the fused `Tensor` instance. Use
`Axpy.ofSMulAdd` to opt in. -/
@[hierarchy_graph algebra_ops]
class Axpy (R : Type u) (X : Type v) where
  axpy : R → X → X → X

@[hierarchy_graph algebra_lawful]
class LawfulAxpy (R : Type u) (X : Type v) [SMul R X] [Add X] [Axpy R X] : Prop where
  axpy_eq : ∀ (a : R) (x y : X), Axpy.axpy a x y = a • x + y

attribute [simp] LawfulAxpy.axpy_eq

/-- Opt-in (non-instance) unfused implementation `a • x + y`. -/
@[instance_reducible]
def Axpy.ofSMulAdd (R : Type u) (X : Type v) [SMul R X] [Add X] : Axpy R X :=
  ⟨fun a x y => a • x + y⟩

theorem Axpy.lawfulAxpy_ofSMulAdd (R : Type u) (X : Type v) [SMul R X] [Add X] :
    @LawfulAxpy R X _ _ (Axpy.ofSMulAdd R X) :=
  @LawfulAxpy.mk R X _ _ (Axpy.ofSMulAdd R X) fun _ _ _ => rfl

end NumLean
