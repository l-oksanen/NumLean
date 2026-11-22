module

public import NumLean.Kernel.Ops.Internal.Copy

/-!
# `copySlice` through NumLean's layouts as one launch: what it computes

The theorems about `copySliceR` (`Ops/Copy.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Copy.lean`:

* `getElem_copySliceR_dest`, `getElem_copySliceR_other`: the entry at the destination of a work item is its source
  entry; an entry outside the destination layout is the entry of `dst`;
* `toVector_copySliceR`: **the result is `Vector.copySlice`** (the law of `TensorType.copySlice`), in every model.
-/
