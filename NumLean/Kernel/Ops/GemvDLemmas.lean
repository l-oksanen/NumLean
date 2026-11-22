module

public import NumLean.Kernel.Ops.Internal.GemvD

/-!
# The matrix-vector product through layouts as one launch: what it computes

The theorems about `gemvNewD` and `gemvD` (`Ops/GemvD.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/GemvD.lean`; the ones to use:

* `gemvNewD_eq`, `gemvD_eq`: **`gemvNewD` and `gemvD` are `gemvNewR` and `gemvR`** in every model, for any
  tensor of zeros (bit for bit on floats). So every theorem about `gemvNewR` and `gemvR` (over `ℝ` they are
  NumLean's `tensorGemvNew` and `tensorGemv`; the rounding bounds of `Ring/`) is one about these;
* `tree_congrD`: the halving tree depends on its `2 ^ lg` lanes only;
* `posZ_shift`, `posZ_congr`: the position of a layout read from integers that start at an offset, and from
  integers that agree on the `3 r + 1` it reads.
-/
