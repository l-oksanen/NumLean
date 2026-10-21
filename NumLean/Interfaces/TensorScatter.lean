module

public import NumLean.Data.Vector.TensorScatter
public import NumLean.Data.Tensor.Basic

@[expose] public section

namespace NumLean

open Tensor

/-- Implementations of ordered scatter-add on tensors of scalars `Tensor K (Fin n)` stored in `Ks`.

No injectivity requirement is imposed on `dstMap`: each logical visit adds to the current
destination payload in traversal order. -/
class TensorScatterAddOps (Ks : Type) (K : Type) [Add K] [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] where
  tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) : Tensor K (Fin m)

/-- Refinement laws for ordered scatter-add implementations. -/
class LawfulTensorScatterAddOps (Ks : Type) (K : Type)
    [Add K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorScatterAddOps Ks K] : Prop where
  toVector_tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) :
    (TensorScatterAddOps.tensorScatterAdd (Ks := Ks) (K := K) src srcMap dst dstMap).toVector =
      Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap

namespace TensorScatterAddOps

variable {Ks : Type} {K : Type} [Add K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [TensorScatterAddOps Ks K] [LawfulTensorScatterAddOps Ks K]

/-- A lawful implementation refines exactly to the ordered Vector fold. -/
theorem toVector_tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) :
    (tensorScatterAdd (Ks := Ks) (K := K) src srcMap dst dstMap).toVector =
      Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap :=
  LawfulTensorScatterAddOps.toVector_tensorScatterAdd (Ks := Ks) (K := K) src srcMap dst dstMap

end TensorScatterAddOps
end NumLean
