module

public import NumLean.Kernel.Ops.Internal.Reduce

/-!
# The sum through NumLean's layouts of any rank: what it computes

The theorems about `sumPartialsR` and `sumR` (`Ops/Reduce.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/Reduce.lean`; the ones to use:

* `getElem_sumPartialsR`: **in every model**, the entry `g` of the first launch is the halving tree over the lane
  sums of the group `g`; a lane adds the entries at the positions of the layout (`Reduce.laneSumF`);
* `read_pos` (with `Axes.Lemmas.posZ_ints1`): the entry a lane reads for the row-major position `e` is
  `xs[xmap (fromFin e)]`;
* `sumR_eq_tensorSum`: **over `ℝ`, `sumR` is NumLean's `tensorSum`**, for layouts of any shape and every number of
  groups `G > 0`;
* `getElem_sumPartials`, `getElem_dotPartials`: the entries of the launches `sumPartials` and `dotPartials` of
  `Lib/ReduceRun.lean`, in every model;
* `sumPartials_one'`: over `ℝ` the sum by one group of the partial sums is their sum, for every storage of the
  tensors.
-/
