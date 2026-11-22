module

public import NumLean.Kernel.Lib.CopyLemmas
public import NumLean.Kernel.Ops.Axpy

/-!
# `copySlice` through NumLean's layouts as one launch

`copySliceR src srcMap dst dstMap hdst`: `dst[dstMap t] := src[srcMap t]` for two layouts `Layout shape h(·)` of
**any shape** and the injectivity of the destination layout: the arguments of NumLean's `TensorType.copySlice`.
One launch of the store kernel `copyN` (`Lib/Copy.lean`) over the normalised axes of the shape for both layouts
(`axpyAxes`, `axpyGrid`, `axpyInts` of `Ops/Axpy.lean`, with the source in the place of `x`), in place in `dst`:
nothing is gathered.

The theorems are in `Ops/CopyLemmas.lean`, proved in `Ops/Internal/Copy.lean`: **`Ops.Lemmas.toVector_copySliceR`,
the result is `Vector.copySlice`**, in every model.

No theorem is kept here: the proof the launch takes is `Ops.Lemmas.axpy_posY_inj` (`Ops/Axpy.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`dst[dstMap t] := src[srcMap t]` through two layouts of any shape**, in place: what NumLean's
`TensorType.copySlice` takes. One launch over the normalised axes of the shape. -/
def copySliceR {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m))
    (hdst : dstMap.Injective) : R^[m] :=
  (copyN (axpyGrid srcMap dstMap).dims.length).runInPlaceWith (copyN.built _) rfl
    (Env.ints (axpyInts srcMap dstMap) _) (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) (axpyGrid srcMap dstMap)
    .here (Update.Lemmas.copyN_independent _ _ _ _ _ m (Lemmas.axpy_posY_inj srcMap dstMap hdst))
    (Update.Lemmas.copyN_inPlace _ _ _ _ _ m)

end NumLean.KernelLang.Ops
