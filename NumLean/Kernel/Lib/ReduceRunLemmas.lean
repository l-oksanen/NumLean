module

public import NumLean.Kernel.Lib.Internal.ReduceRun

/-!
# The sum and the dot product on tensors: what the launches compute

The theorems about the launches `sumPartials` and `dotPartials` of `Lib/ReduceRun.lean`, in the namespace `Lemmas`.
They are proved in `Lib/Internal/ReduceRun.lean`; the ones to use:

* `getElem_sumPartials`, `getElem_dotPartials`: **in every model**, the entry `g` of the launch is the halving
  tree `Reduce.tree` over the lane sums (`Reduce.laneSum`) or the lane dot products (`Reduce.laneDot`) of the
  group `g`;
* `sumPartials_one'`: over `ℝ` the sum by one group of the partial sums is their sum, for every storage of the
  tensors.
-/
