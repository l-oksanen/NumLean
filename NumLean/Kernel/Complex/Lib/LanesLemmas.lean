module

public import NumLean.Kernel.Complex.Internal.Lanes

/-!
# Complex reductions as a fixed tree: what the kernels compute

The theorems about the kernels of `Complex/Lib/Lanes.lean`. They are proved in `Complex/Internal/Lanes.lean`; the
ones to use, each in every model:

In the namespace `Cx.Lemmas`:

* `csumN_group`, `cdotN_group`, `cgemvN_group`: **what a group stores**: one pair, at its own index `g`: the
  halving tree `Cx.tree` over the values of its `2 ^ lg` lanes (`Cx.laneSumF`, `Cx.laneDotF`, `Cx.rowLane`, read
  at the positions `Axes.posZ` of the layouts), for `cgemvLanesN` times `alpha` (`Cx.mul`); and in every step its
  stores to the shared array go to different locations (`Prog.RaceFree`);
* `outStores_csumN`, `outStores_cdotN`, `outStores_cgemvN`: the stores of a launch to the flat output: for every
  group `g`, the two parts of its value (`Cx.part`) at `2 g` and `2 g + 1`;
* `csumN_independent`, `cdotN_independent`, `cgemvN_independent`: **the launch is independent**, for every input,
  layout, grid of groups and output size: the proposition that `Kernel.runNew` demands;
* `re_tree`, `im_tree`: the parts of the tree on pairs are the real trees `Reduce.tree` of the parts (what the
  rounding bounds use).

In the namespace `Cx.Lanes.Lemmas`:

* `body_group`: the same for any general complex lane program `Cx.Lanes.body` (any number of iterations and any
  update per lane, any expression of the value of the tree stored);
* `lanes_out`: for any program of this shape (a first step that computes the lane values, the levels of the tree,
  a last step in which the first work item stores);
* `levels_inv`, `level_pair`, `level_pair_raceFree`: **the halving tree in a shared array of `real[2]` computes
  `Cx.tree`**;
* `scalarsAt_pair`, `independent_pairs`: a store of a pair to an output of `real[2]` is the stores of its two
  parts, and stores of pairs at the indices of their groups are independent.
-/
