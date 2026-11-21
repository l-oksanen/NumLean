module

public import NumLean.Kernel.Lib.Internal.ScatterOpN

/-!
# Updates of a destination layout from an operand: what they compute

The theorems about `scatterOpN op r` and `scatterOp2N op r` (`Lib/ScatterOpN.lean`), in the namespace
`Update.Lemmas`. They are declared and proved in `Lib/Internal/ScatterOpN.lean`; the ones to use, with the integer
parameters `f` (`Env.ints`):

* `scatterOpN_countAt`, `scatterOpN_destAt`, `scatterOpN_valAt`: a work item has one slot, at its position in the
  layout of `y` (`Update.posN`), with `op.eval c y[ypos] x[e]`, in every model;
* `scatterOp2N_countAt`, `scatterOp2N_destAt`, `scatterOp2N_valAt`: the same for an operand read through a layout
  of its own, `op.eval c y[ypos] x[xpos]`;
* `scatterOpN_independent`, `scatterOp2N_independent`: the launch is independent when different work items have
  different positions in the layout of `y`;
* `scatterOpN_inPlace`, `scatterOp2N_inPlace`: the launch may store into the buffer `y` it reads
  (`StoreKernel.InPlace`), so `StoreKernel.runInPlace` can be called; no hypothesis on the layouts.
-/
