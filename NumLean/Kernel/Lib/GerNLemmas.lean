module

public import NumLean.Kernel.Lib.Internal.GerN

/-!
# The rank-one update through a layout of any rank: what it computes

The theorems about `gerN r` (`Lib/GerN.lean`), in the namespace `Update.Lemmas`. They are proved in
`Lib/Internal/GerN.lean`; the ones to use, with the integer parameters `f` (`Env.ints`; `f 0 = J`, then the layout
of `A`):

* `gerN_countAt`, `gerN_destAt`, `gerN_valAt`: a work item has one slot, at its position in the layout of `A`
  (`Update.posN f r 1`), with `(alpha * u[e / J]) * v[e % J] + A[apos]`, fused, in every model;
* `gerN_independent`: the launch is independent when different work items have different positions in the layout
  of `A`;
* `gerN_inPlace`: the launch may store into the buffer `A` it reads (`StoreKernel.InPlace`), so
  `StoreKernel.runInPlace` can be called; no hypothesis on the layout.
-/
