module

public import NumLean.Meta.HierarchyGraph

@[expose] public section

namespace NumLean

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
