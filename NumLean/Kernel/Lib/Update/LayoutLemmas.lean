module

public import NumLean.Kernel.Lib.Internal.Update.Layout

/-!
# Updates in place through layouts of any rank: what they compute

The theorems about `updN op r`, `scalN r`, `axpySelfN r` and `gerN r` (`Lib/Update/Layout.lean`), in the namespace
`Update.Lemmas`. They are proved in `Lib/Internal/Update/Layout.lean`; the ones to use, with the integer parameters
`f` (`Env.ints`):

* `updN_countAt`, `updN_destAt`, `updN_valAt`: a work item has one slot, at its position in the layout of `y`
  (`Update.posN f r (updN.yB rowMajor r)`), with `op.eval c y[ypos] x[xpos]` (`xpos` is `updN.xAt`: the work item
  itself for a row-major operand), in every model, for every update `op`;
* `updN_independent`: the launch is independent when different work items have different positions in the layout
  of `y`; `updN_inPlace`: it may store into the buffer `y` it reads (`StoreKernel.InPlace`), so
  `StoreKernel.runInPlace` can be called, with no hypothesis on the layouts;
* the same for `scalN` (`scalN_valAt`: `c * y[ypos]`), `axpySelfN` (`axpySelfN_valAt`: `a * d[spos] + d[dpos]`,
  fused; `axpySelfN_inPlace` when no source position is a destination position) and `gerN` (`gerN_valAt`);
* `posN_getD`: `Update.posN` from a list of integer parameters, as the offset plus `Axes.dot` of the indices of the
  work item with the strides; `Layout.Lemmas.posN_ints0`, `posN_ints0_inj`: with the integers of one layout, the
  entry the layout sends the index to, and the independence from an injective layout.

For a kernel of one's own over `r` axes: `Expr.Lemmas.loads_layoutPos`, `Expr.Lemmas.loads_posAt` (the index
expressions of `IR/Axes.lean` perform no load; `IR/Internal/AxesLoads.lean`), the hypotheses of
`StoreKernel.Lemmas.inPlace_of_own`.
-/
