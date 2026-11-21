module

public import NumLean.Kernel.Lib.Internal.ScalN

/-!
# The scaling of the entries of a layout, with one buffer: what it computes

The theorems about `scalN r` (`Lib/ScalN.lean`), in the namespace `Update.Lemmas`. They are declared and proved in
`Lib/Internal/ScalN.lean`; the ones to use, with the integer parameters `f` (`Env.ints`):

* `scalN_countAt`, `scalN_destAt`, `scalN_valAt`: a work item has one slot, at its position in the layout of `y`
  (`Update.posN f r 0`), with `c * y[ypos]`, in every model;
* `scalN_independent`: the launch is independent when different work items have different positions in the layout
  of `y`;
* `scalN_inPlace`: the launch may store into the buffer `y` it reads (`StoreKernel.InPlace`), so
  `StoreKernel.runInPlace` can be called; no hypothesis on the layout.
-/
