module

public import NumLean.Kernel.Ops.Internal.ScatterAdd

/-!
# The ordered scatter-add through NumLean's layouts as one launch: what it computes

The theorems about `scatterAddRed` (`Ops/ScatterAdd.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/ScatterAdd.lean`; the one to use:

* `toVector_scatterAddRed`: **the `Vector` of the launch is `Vector.tensorScatterAdd`** (the reference of
  `TensorScatterAddOps`, `NumLean/Interface/Spec/TensorScatter.lean`), in every model: every destination
  receives its contributions in the order of the indices, bit for bit on floats.
-/
