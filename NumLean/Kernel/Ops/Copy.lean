module

public import NumLean.Kernel.Ops.Axpy

/-!
# `copySlice` through NumLean's layouts as one launch

`copySliceR src srcMap dst dstMap hdst`: `dst[dstMap t] := src[srcMap t]` for two layouts `Layout shape h(·)` of
**any shape** and the injectivity of the destination layout: the arguments of NumLean's `TensorType.copySlice`.
One launch of the store kernel `updN .set` (`Lib/Update/Layout.lean`) over the normalised axes of the shape for both
layouts (`update` of `Ops/Axpy.lean`, with the source in the place of `x`), in place in `dst`: nothing is
gathered.

The theorems are in `Ops/CopyLemmas.lean`, proved in `Ops/Internal/Copy.lean`: **`Ops.Lemmas.toVector_copySliceR`,
the result is `Vector.copySlice`**, in every model.

No theorem is kept here.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`dst[dstMap t] := src[srcMap t]` through two layouts of any shape**, in place: what NumLean's
`TensorType.copySlice` takes. One launch of `updN .set` over the normalised axes of the shape. -/
def copySliceR {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m))
    (hdst : dstMap.Injective) : R^[m] :=
  update .set 0 src srcMap dst dstMap hdst

end NumLean.KernelLang.Ops
