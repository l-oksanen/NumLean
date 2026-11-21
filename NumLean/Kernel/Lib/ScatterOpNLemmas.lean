module

public import NumLean.Kernel.Lib.Internal.ScatterOpN

/-!
# Updates of a destination layout from an operand: what they compute

The theorems about `scatterOpN op r` and `scatterOp2N op r` (`Lib/ScatterOpN.lean`), in the namespace
`Update.Lemmas`. They are proved in `Lib/Internal/ScatterOpN.lean`; the ones to use, with the integer parameters
`f` (`Env.ints`), for `k` one of `scatterOpN`, `scatterOp2N`:

* `k_countAt`, `k_destAt`, `k_valAt`: a work item has one slot, at its position in the layout of `y`
  (`Update.posN`), with `op.eval c y[ypos] x[e]` (for `scatterOp2N`: `x[xpos]`), in every model;
* `k_independent`: the launch is independent when different work items have different positions in the layout of
  `y`;
* `k_inPlace`: the launch may store into the buffer `y` it reads (`StoreKernel.InPlace`), so
  `StoreKernel.runInPlace` can be called; no hypothesis on the layouts.
-/
