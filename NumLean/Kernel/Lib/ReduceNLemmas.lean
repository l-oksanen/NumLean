module

public import NumLean.Kernel.Lib.Internal.ReduceN

/-!
# The sum and the dot product through layouts of any rank: what they compute

The theorems about `sumLanesN`, `dotLanesN` and `gemvLanesN` (`Lib/ReduceN.lean`), in the namespace
`Reduce.Lemmas`. They are declared and proved in `Lib/Internal/ReduceN.lean`; the ones to use are

* `sumN_group`, `dotN_group`, `gemvN_group`: **what a group stores**, in every model: one value, at its own index
  `g`: the halving tree `Reduce.tree` over the values of its lanes (`Reduce.laneSumF`, `laneDotF`, `rowLane`, read
  at the positions `Axes.posZ` of the layout); and in every step its stores to the shared array go to different
  locations;
* `outStores_sumN`, `outStores_dotN`, `outStores_gemvN`: the stores of a launch: for every group `g`, its value at
  `(g : Int)`;
* `sumN_independent`, `dotN_independent`, `gemvN_independent`: the launch is independent, the proposition that
  `Kernel.run` demands;
* `lanesBody_group`: the same for any general lane program `Reduce.lanesBody` (any number of iterations and any
  update per lane);
* `posAt_eval`: the position `sumLanesN` computes for the entry at a row-major position is `Axes.posZ`.
-/
