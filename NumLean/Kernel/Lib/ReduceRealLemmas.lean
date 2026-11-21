module

public import NumLean.Kernel.Lib.Internal.ReduceReal

/-!
# The reductions over `ℝ`: the tree of the lane sums is the sum

Over `ℝ` the fixed tree of `Lib/Reduce.lean` is the sum of what it adds, whatever its shape. The theorems are
declared and proved in `Lib/Internal/ReduceReal.lean`, in the namespace `Reduce.Lemmas`; the ones to use are

* `tree_eq_sum`: the halving tree over `2 ^ lg` lanes is the sum of the lanes;
* `laneSum_real`, `laneDot_real`: a lane is the sum of its entries (of its products);
* `sum_laneSum`, `sum_laneDot`: the lane sums of a view add up to the sum of its entries (to its dot product
  with another view), by `sum_lanes` (the lanes partition the entries);
* `laneSumF_real`, `laneDotF_real`, `rowLane_real`, and `sum_laneSumF`, `sum_laneDotF`, `sum_rowLane`: the same for
  the lanes read through a layout (`Lib/ReduceN.lean`), by `sum_laneT` (the lanes partition the row-major
  positions);
* `sum_groups`: the values the groups store add up to the sum over all lanes.
-/
