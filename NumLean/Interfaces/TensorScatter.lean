module

public import NumLean.Data.Vector.TensorScatter
public import NumLean.Interfaces.VectorType.Basic

@[expose] public section

namespace NumLean

open Tensor VectorType

/-- Implementations of ordered scatter-add on vector-like tensor storage.

No injectivity requirement is imposed on `dstMap`: each logical visit adds to the current
destination payload in traversal order. -/
class TensorScatterAddOps (Ks : Nat → Type) (K : Type) [Add K] [VectorType Ks K] where
  tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Ks n) (srcMap : Layout shape h(n))
    (dst : Ks m) (dstMap : Layout shape h(m)) : Ks m

/-- Refinement laws for ordered scatter-add implementations. -/
class LawfulTensorScatterAddOps (Ks : Nat → Type) (K : Type)
    [Add K] [VectorType Ks K] [TensorScatterAddOps Ks K] : Prop where
  toVector_tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Ks n) (srcMap : Layout shape h(n))
    (dst : Ks m) (dstMap : Layout shape h(m)) :
    toVector (TensorScatterAddOps.tensorScatterAdd (Ks := Ks) (K := K) src srcMap dst dstMap) =
      Vector.tensorScatterAdd (toVector src) srcMap (toVector dst) dstMap

namespace TensorScatterAddOps

instance {K : Type} [Add K] : TensorScatterAddOps (Vector K) K where
  tensorScatterAdd := Vector.tensorScatterAdd

instance {K : Type} [Add K] : LawfulTensorScatterAddOps (Vector K) K where
  toVector_tensorScatterAdd := by intros; rfl

end TensorScatterAddOps

namespace TensorScatterAddOps

variable {Ks : Nat → Type} {K : Type} [Add K] [VectorType Ks K]
  [TensorScatterAddOps Ks K] [LawfulTensorScatterAddOps Ks K]

/-- A lawful implementation refines exactly to the ordered Vector fold. -/
theorem toVector_tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Ks n) (srcMap : Layout shape h(n))
    (dst : Ks m) (dstMap : Layout shape h(m)) :
    toVector (tensorScatterAdd (Ks := Ks) (K := K) src srcMap dst dstMap) =
      Vector.tensorScatterAdd (toVector src) srcMap (toVector dst) dstMap :=
  LawfulTensorScatterAddOps.toVector_tensorScatterAdd (Ks := Ks) (K := K) src srcMap dst dstMap

end TensorScatterAddOps
end NumLean
