module

public import NumLean.Kernel.Lib.Internal.Copy

/-!
# Copies through layouts of any rank: what they compute

The theorems about `copyN r` (`Lib/Copy.lean`), in the namespace `Update.Lemmas`, proved in
`Lib/Internal/Copy.lean`, with the integer parameters `f` (`Env.ints`):

* `copyN_countAt`, `copyN_destAt`, `copyN_valAt`: a work item has one slot, at its position in the layout of `y`
  (`Update.posN f r (r + 1)`), with `x[xpos]` (`xpos = Update.posN f r 0`), in every model;
* `copyN_independent`: the launch is independent when different work items have different positions in the layout
  of `y`;
* `copyN_inPlace`: the launch may store into `y`, with no hypothesis.
-/
