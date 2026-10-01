module

public import NumLean.Data.Tensor.View
public import NumLean.Interfaces.TensorScatter

@[expose] public section

namespace NumLean
namespace Tensor

variable {Ks : Nat → Type} {K : Type} [Add K] [VectorType Ks K]
  [HasDefaultFlatRepr K Ks] [HasFlatRepr K Ks 1]
  [TensorScatterAddOps Ks K]

/-- Scatter-add scalar tensor values through arbitrary source and destination layouts.

The destination layout may be non-injective; repeated locations accumulate in logical traversal
order. -/
def scatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) : Tensor K (Fin m) :=
  { data := TensorScatterAddOps.tensorScatterAdd (Ks := Ks) (K := K)
      src.data (srcMap.cast _ _ rfl (by simp)) dst.data (dstMap.cast _ _ rfl (by simp)) }

/-- Scatter-add from a scalar source view into a scalar destination view backed by packed vectors. -/
def View.scatterAdd {m n nJ : Nat} {J : Type} {r : Rank} {shape : Shape r}
    [IndexType J nJ] [TensorIndexType J nJ r shape]
    (src : View K J (Fin n)) (dst : View K J (Fin m)) : Tensor K (Fin m) :=
  Tensor.scatterAdd src.data src.layout dst.data dst.layout

end Tensor
end NumLean
