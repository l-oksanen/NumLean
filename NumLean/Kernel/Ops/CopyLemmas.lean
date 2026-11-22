module

public import NumLean.Kernel.Ops.Internal.Copy

/-!
# `copySlice` through NumLean's layouts as one launch: what it computes

The theorems about `copySliceR` (`Ops/Copy.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Copy.lean`:

* `toVector_copySliceR`: **the result is `Vector.copySlice`** (the law of `TensorType.copySlice`), in every model.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

section

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`copySliceR` is `Vector.copySlice`**, in every model. -/
theorem toVector_copySliceR {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) :
    (copySliceR src srcMap dst dstMap hdst).toVector = Vector.copySlice src.toVector srcMap dst.toVector dstMap hdst :=
  Internal.toVector_copySliceR src srcMap dst dstMap hdst

end

end NumLean.KernelLang.Ops.Lemmas
