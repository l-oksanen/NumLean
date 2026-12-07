/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.RCOps
public import NumLean.Meta.HierarchyGraph

/-!
# `CopyInto`: in-place copy

`CopyInto X` provides `copyInto x dst`, which writes `x` into `dst` reusing `dst`'s buffer when it is
unique. The law `copyInto_eq : copyInto x dst = x` is a field of the class, since it holds for every
instance, floats included. `CopyInto.byValue` is the plain implementation, opt-in as a `def`. There is no
`LawfulCopyInto`: a copy does no arithmetic. `axpy 1 x (0 • dst)` is not a replacement: a NaN in `dst` would
survive (`0 * NaN = NaN`), and it costs an extra pass. The instances are `instCopyIntoOfRCOps` (scalars),
`instCopyIntoProd` (componentwise) and `Tensor.instCopyInto` (`Tensor/Instances/CopyInto.lean`: every
storage, one `TensorType.copySlice` on the identity layout, which is one `memcpy` for contiguous `Buffer`
storage).
-/

@[expose] public section

namespace NumLean

/-- In-place copy: `copyInto x dst` is `x` written into `dst`.

`dst`'s buffer is reused when it is unique. `dst` is never read (a `0 • dst` would let a NaN in
`dst` through), and `x` is only read. The law `copyInto x dst = x` is a field, not a
`LawfulCopyInto` class: it holds for every instance, floats included, because a copy does no
arithmetic. Use `CopyInto.byValue` to opt in to the plain implementation. -/
@[hierarchy_graph algebra_ops]
class CopyInto (X : Type u) where
  copyInto : X → X → X
  copyInto_eq : ∀ x dst : X, copyInto x dst = x := by intros; rfl

attribute [simp] CopyInto.copyInto_eq

/-- Opt-in (non-instance) implementation that returns `x` and ignores `dst`. -/
@[instance_reducible]
def CopyInto.byValue (X : Type u) : CopyInto X :=
  ⟨fun x _ => x, by intros; rfl⟩

/-- Scalars are copied by value. -/
instance instCopyIntoOfRCOps {R K : Type} [FieldOps R] [RCOps R K] : CopyInto K :=
  CopyInto.byValue K

/-- Products are copied componentwise. -/
instance instCopyIntoProd {X Y : Type _} [CopyInto X] [CopyInto Y] : CopyInto (X × Y) where
  copyInto x dst := (CopyInto.copyInto x.1 dst.1, CopyInto.copyInto x.2 dst.2)
  copyInto_eq _ _ := Prod.ext (CopyInto.copyInto_eq _ _) (CopyInto.copyInto_eq _ _)

end NumLean
