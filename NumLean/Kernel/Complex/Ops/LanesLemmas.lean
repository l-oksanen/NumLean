module

public import NumLean.Kernel.Complex.Internal.LanesOps
public import NumLean.Kernel.Complex.Internal.LanesRounding

/-!
# Complex reductions and the matrix-vector product by lanes: what the operations compute

The theorems about the operations of `Complex/Ops/Lanes.lean`. They are proved in
`Complex/Internal/LanesOps.lean` and `Complex/Internal/LanesRounding.lean`; the ones to use:

**In every model** (namespace `Ops.Lemmas`):

* `getElem_csumPartialsL`, `getElem_cdotPartialsL`: the entry `g` of the first launch of a reduction is the
  halving tree over the lanes of the group `g`; `Cx.Lemmas.getElem_sumPairs`: the second launch;
* `csumL_eq_reduce2`, `cdotL_eq_reduce2`: **the reductions are `Cx.reduce2`** (the two launches on pairs) over the
  lanes of the pairs the layouts select;
* `getElem_cgemvNewPL`, `getElem_cgemvNewPL_row`: **the entry of the fresh product for the row `i`** is `alpha`
  times the tree over the lanes of the row (`cgemvRowL`);
* `atLayout_cscatterOpt`: the entry of an update from a row-major operand at the image of an index;
* `read_pairs_pos`, `read_pairs_dotX`, `read_pairs_dotY`: the pair a lane reads for a row-major position is the
  pair of the entry the layout sends that index to;
* `Cx.Lemmas.getElem_pairs_runNew`: the pairs of a launch into a fresh flat output whose groups store one pair
  each; `Cx.Lemmas.tree_congr`, `laneAdd_congr`, `laneMulAdd_congr`: the specifications depend on what they read
  only.

**The rounding bounds** (namespace `Ops.Lemmas`; for `[LawfulRoundingROps R] [LawfulRoundingRCOps K]
[ComplexPairArith R K]` and `AddZeroExact R`), each with the statement of the field of
`LawfulRoundingComplexTensorRingOps`: `csumL_error_le`, `cdotL_error_le` (for every number of groups `G > 0`),
`cgemvNewL_error_le`, `cgemvL_error_le`; `cgemvRowL_approx`: a row approximates the sum of its products within the
bound of a sum of `N` complex products.

**Over `ℂ`** (namespace `Ops.Internal`, `Complex/Internal/TensorRingOpsLanes.lean`, listed in
`Complex/TensorRingOpsLemmas.lean`): `csumL_eq_tensorSum`, `cdotL_eq_tensorDot`, `cgemvNewL_eq_tensorGemvNew`,
`cgemvL_eq_tensorGemv`: the operations are NumLean's `TensorRingOps` methods.
-/
