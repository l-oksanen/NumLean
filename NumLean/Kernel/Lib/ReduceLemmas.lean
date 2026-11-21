module

public import NumLean.Kernel.Lib.Internal.Reduce

/-!
# The reductions compute the fixed tree of the lane sums: what they compute

The theorems about `sumLanes` and `dotLanes` (`Lib/Reduce.lean`), in the namespace `Lemmas`. They are proved level
by level in `Lib/Internal/Reduce.lean`; the ones to use are

* `evalGroup_sum`, `evalGroup_dot`: **what a group stores**, in every model: at its own position, the halving
  tree `Reduce.tree` of the sums (or dot products) of its lanes;
* `outStores_sum`, `outStores_dot`: the stores of a launch;
* `sum_independent`, `dot_independent`: the launch is independent, the proposition that `Kernel.run` demands.
-/
