module

public import NumLean.Kernel.Ops.Internal.Map

/-!
# Element-wise maps of tensors by the kernel of their tree: what they compute

The theorems about `mapK`, `zipK` (`Ops/Map.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Map.lean`:

* `getElem_mapK`, `getElem_zipK`: every entry is the tree at the entries, in every model;
* `toVector_mapK`, `toVector_zipK`: **the map (zip) of `f`** when the tree computes `f` (`IsMap₁`, `IsMap₂`): the
  result of `TensorKernelOps.tensorMap` and `tensorZip` (`Vector.tensorMap`, `Vector.tensorZip`) on a tensor
  read whole and in order.
-/
