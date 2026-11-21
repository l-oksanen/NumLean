module

public import NumLean.Kernel.Lib.Internal.AxpySelfN

/-!
# The update of a buffer from itself through two layouts of any rank: what it computes

The theorems about `axpySelfN r` (`Lib/AxpySelfN.lean`), in the namespace `Update.Lemmas`. They are proved in
`Lib/Internal/AxpySelfN.lean`; the ones to use, with the integer parameters `f` (`Env.ints`):

* `axpySelfN_countAt`, `axpySelfN_destAt`, `axpySelfN_valAt`: a work item has one slot, at its position in the
  layout of the destination (`Update.posN f r (r + 1)`), with `a * d[spos] + d[dpos]`, fused, in every model
  (`spos` is `Update.posN f r 0`);
* `axpySelfN_independent`: the launch is independent when different work items have different positions in the
  layout of the destination;
* `axpySelfN_inPlace`: the launch may store into the buffer it reads (`StoreKernel.InPlace`), so
  `StoreKernel.runInPlace` can be called, when no source position of a work item is a destination position of a
  work item.

`Update.Lemmas.posN_getD` (`Lib/UpdateNLemmas.lean`) reads `Update.posN` from a list of integer parameters.
-/
