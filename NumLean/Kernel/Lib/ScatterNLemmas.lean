module

public import NumLean.Kernel.Lib.Internal.ScatterN

/-!
# Scattering through a layout of any rank: what it computes

The theorems about `scatterN r` and `scatterAddN r` (`Lib/ScatterN.lean`), in the namespace `Update.Lemmas`. They
are proved in `Lib/Internal/ScatterN.lean`; the ones to use, with the integer parameters `f` (`Env.ints`):

* `scatterN_countAt`, `scatterN_destAt`, `scatterN_valAt`: a work item has one slot, at its position in the layout
  (`Update.posN f r 0`), with `x[e]`, in every model;
* `scatterAddN_countAt`, `scatterAddN_destAt`, `scatterAddN_valAt`: the same, with `beta * y[ypos] + x[e]`, fused;
* `scatterN_independent`, `scatterAddN_independent`: the launch is independent when different work items have
  different positions in the layout;
* `scatterAddN_inPlace`: the launch may store into the buffer `y` it reads (`StoreKernel.InPlace`), so
  `StoreKernel.runInPlace` can be called; no hypothesis on the layout. (`scatterN` does not read its output.)
* `Layout.Lemmas.posN_ints0`, `Layout.Lemmas.posN_ints0_inj`: with the integers of a layout (`Layout.ints0`,
  `Layout.grid1`, `Run/Layout.lean`) the position of a work item is the entry the layout sends its index to, and
  an injective layout sends different work items to different positions (the hypothesis of independence).
-/
