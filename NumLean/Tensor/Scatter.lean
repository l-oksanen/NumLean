module

public import NumLean.Tensor.View
public import NumLean.Interface.TensorScatter

/-!
# Scatter-add of tensors

`Tensor.scatterAdd src srcMap dst dstMap` adds the entries of `src` read through `srcMap` into
`dst` at the locations of `dstMap`; the destination layout may be non-injective, and repeated
locations accumulate in logical traversal order (`TensorScatterAddOps`). `View.scatterAdd` is the
same for views of vectors.
-/

@[expose] public section

namespace NumLean
namespace Tensor

variable {Ks : Type} {K : Type} [Add K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [TensorScatterAddOps Ks K]

/-- Scatter-add scalar tensor values through arbitrary source and destination layouts.

The destination layout may be non-injective; repeated locations accumulate in logical traversal
order. -/
def scatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) : Tensor K (Fin m) :=
  TensorScatterAddOps.tensorScatterAdd (Ks := Ks) (K := K) src srcMap dst dstMap

/-- Scatter-add from a scalar source view into a scalar destination view backed by packed vectors. -/
def View.scatterAdd {m n nJ : Nat} {J : Type} {r : Rank} {shape : Shape r}
    [IndexType J nJ] [TensorIndexType J nJ r shape]
    (src : View K J (Fin n)) (dst : View K J (Fin m)) : Tensor K (Fin m) :=
  Tensor.scatterAdd src.data src.layout dst.data dst.layout

end Tensor
end NumLean
