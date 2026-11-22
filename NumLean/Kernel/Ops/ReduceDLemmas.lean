module

public import NumLean.Kernel.Ops.Internal.ReduceD

/-!
# The sum and the dot product into fresh outputs, with one launch for one group: what they compute

The theorems about `sumPartialsD`, `sumD`, `dotPartialsD`, `dotD` (`Ops/ReduceD.lean`), in the namespace
`Ops.Lemmas`. They are proved in `Ops/Internal/ReduceD.lean`; the ones to use:

* `sumPartialsD_eq`, `dotPartialsD_eq`: **the launches into fresh outputs are `sumPartialsR`, `dotPartialsR`**
  for any tensor of zeros, in every model;
* `sumD_one`, `dotD_one`: with one group, `sumD` and `dotD` are that one launch;
  `getElem_sumPartialsR_one`, `getElem_dotPartialsR_one`: its value is the halving tree over the `2 ^ 8` lanes of
  all the entries, in every model;
* `sumD_eq_sumR`, `dotD_eq_dotR`: with another number of groups they are `sumR`, `dotR`, for any tensors of
  zeros;
* `sumD_eq_tensorSum`, `dotD_eq_tensorDot`: **over `ℝ` they are NumLean's `tensorSum`, `tensorDot`**, for
  layouts of any shape and every number of groups `G > 0`.

The rounding bounds (`Ops.Internal.sumD_error_le`, `dotD_error_le`) are in `Ring/Internal/RoundingD.lean`.
-/
