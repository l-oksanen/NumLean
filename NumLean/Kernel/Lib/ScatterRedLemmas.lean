module

public import NumLean.Kernel.Lib.Internal.ScatterRed

/-!
# The ordered scatter-add of one destination per work item: what it computes

The theorems about `scatterRedN p` (`Lib/ScatterRed.lean`), in the namespace `Update.Lemmas`. They are proved in
`Lib/Internal/ScatterRed.lean`; the ones to use, with the integer parameters `f` (`Env.ints`):

* `scatterRedN_countAt`, `scatterRedN_destAt`, `scatterRedN_valAt`: a work item has one slot, at its position in
  the layout of the destination (`Update.posN f p 0`), with the value
  `forLoop 0 T (fun t acc => acc + src[spos + t * sred]) dst[dpos]` in every model: the contributions added in
  order;
* `scatterRedN_independent`: the launch is independent when different work items have different destinations;
* `scatterRedN_inPlace`: the launch may store into the destination it reads (`StoreKernel.InPlace`), with no
  hypothesis.
-/
