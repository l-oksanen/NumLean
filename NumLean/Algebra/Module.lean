module

public import NumLean.Algebra.Group
public import NumLean.Meta.HierarchyGraph

/-!
# Module and fused `axpy` classes

Tier 1. There is no separate `ModuleOps` class: the computational operation for a module action is
exactly `SMul K X`. `LawfulModuleOps` records the laws of that action; `Axpy` is the fused
`a • x + y` (data only) and `LawfulAxpy` states what it computes.
The Mathlib `Module` bridges are in `NumLean/Algebra/Bridge/Algebra.lean`.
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
