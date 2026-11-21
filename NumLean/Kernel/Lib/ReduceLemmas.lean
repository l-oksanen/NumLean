module

public import NumLean.Kernel.Lib.Internal.Reduce

/-!
# The reductions compute the fixed tree of the lane sums: what they compute

The theorems about `sumLanes` and `dotLanes` (`Lib/Reduce.lean`), in the namespace `Reduce.Lemmas`. They are
declared and proved level by level in `Lib/Internal/Reduce.lean`; the ones to use are

* `evalGroup_sum`, `evalGroup_dot`: **what a group stores**, in every model: at its own position, the halving
  tree `Reduce.tree` of the sums (or dot products) of its lanes;
* `outStores_sum`, `outStores_dot`: the stores of a launch: for every group `g` of the grid, its value at
  `(g : Int)`;
* `sum_independent`, `dot_independent`: the launch is independent, the proposition that `Kernel.run` demands;
* `sum_group`, `dot_group`: what a group stores together with the fact that in every step its stores to the shared
  array go to different locations (`Prog.RaceFree`);
* `lanes_out`: the same for any program of the shape of `sumLanes` (a step that computes the lane values, the
  levels of the tree `level_pair`, `levels_inv`, a step in which the first work item stores), from which the
  kernels of `Lib/ReduceN.lean` are proved;
* `axisIndex_one`: the index of the group `g` along the one axis of a launch is `g`.
-/
