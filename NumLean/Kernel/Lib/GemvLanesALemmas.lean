module

public import NumLean.Kernel.Lib.Internal.GemvLanesA

/-!
# The matrix-vector product as lanes with the vector through its layout: what it computes

The theorems about `gemvLanesAN lg ra rx` (`Lib/GemvLanesA.lean`), in the namespace `Reduce.Lemmas`. They are
proved in `Lib/Internal/GemvLanesA.lean`; the ones to use, with the integer parameters `f` (`Env.ints`):

* `gemvAN_group`, `outStores_gemvAN`: **a group stores, at its index, `alpha` times the halving tree over the
  lanes of its row** (`Reduce.rowLaneX`), in every model;
* `gemvAN_independent`: the launch is independent, for every input, layouts, number of rows and output size;
* `rowLaneX_eq`: a lane that reads `x` through a layout is `Reduce.rowLane` of a row-major copy with the same
  entries;
* `lanesBodyF_group`, `lanes_outF`: what a group of a lane program stores when its last step stores a function
  of the value of the tree (for a lane kernel of one's own).
-/
