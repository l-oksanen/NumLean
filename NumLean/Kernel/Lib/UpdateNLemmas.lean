module

public import NumLean.Kernel.Lib.Internal.UpdateN

/-!
# Updates in place through layouts of any rank: what they compute

The theorems about `axpyN r` (`Lib/UpdateN.lean`), in the namespace `Update.Lemmas`. They are proved in
`Lib/Internal/UpdateN.lean`; the ones to use, with the integer parameters `f` (`Env.ints`):

* `axpyN_countAt`, `axpyN_destAt`, `axpyN_valAt`: a work item has one slot, at its position in the layout of `y`
  (`Update.posN f r (r + 1)`), with `a * x[xpos] + y[ypos]`, fused, in every model;
* `axpyN_independent`: the launch is independent when different work items have different positions in the layout
  of `y`;
* `axpyN_inPlace`: the launch may store into the buffer `y` it reads (`StoreKernel.InPlace`), so
  `StoreKernel.runInPlace` can be called; no hypothesis on the layouts;
* `posN_getD`: `Update.posN` from a list of integer parameters, as the offset plus `Axes.dot` of the indices of the
  work item with the strides.

For a kernel of one's own over `r` axes: `Expr.Lemmas.loads_layoutPos`, `Expr.Lemmas.loads_posAt` (the index
expressions of `IR/Axes.lean` perform no load; `IR/Internal/AxesLoads.lean`), the hypotheses of
`StoreKernel.Lemmas.inPlace_of_own`.
-/
