module

public import NumLean.Kernel.Lib.Internal.Slice

/-!
# A contiguous part of a tensor: what the two operations compute

The theorems about `sliceT` and `placeT` (`Lib/Slice.lean`), in the namespace `Lemmas`. They are proved in
`Lib/Internal/Slice.lean`; the ones to use:

* `Lemmas.getElem_sliceT`: the entry `e` of `sliceT off len x` is `x` read at `off + e`, in every model;
* `Lemmas.getElem_placeT`: the entries of `placeT off x y`: `x[g - off]` inside `off, …, off + k - 1`, else `y[g]`;
* `placeS.Lemmas.independent` (in `Lib/Slice.lean`): a launch of `placeS` is independent.
-/
