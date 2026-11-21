module

public import NumLean.Kernel.Ops.Internal.ReduceChunk

/-!
# The reductions in the order of the host: what they compute

The theorems about the operations of `Ops/ReduceChunk.lean`, in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/ReduceChunk.lean`; the ones to use:

* `getElem_sumC`: **in every model**, the entry `0` of `sumC` is the halving tree over the `16` lane sums; a lane
  adds the entries at the positions of the layout (`Reduce.laneSumF` with the stride `16`);
* `getElem_dotC`: **in every model**, the entry `0` of `dotC` is the halving tree over the `16` lane dot products
  (`Reduce.laneDotF`: every product added by one fused multiply-add);
* `getElem_gemvRowsC`: **in every model**, the row `i` of `gemvRowsC` is the halving tree over the `16` lanes of
  the row (`Reduce.rowLane`);
* `sumC_eq_tensorSum`: **over `ℝ`, `sumC` is NumLean's `tensorSum`**, for layouts of any shape;
* `dotC_eq_tensorDot`: **over `ℝ`, `dotC` is NumLean's `tensorDot`** (where `star` is the identity);
* `gemvRowsC_real`: over `ℝ` the row of the index `ti` is `∑ₖ A[amap (ti, k)] * x[xmap k]`;
* `gemvC_eq_tensorGemv`, `gemvNewC_eq_tensorGemvNew`: **over `ℝ`, `gemvC` is NumLean's `tensorGemv`** and
  `gemvNewC` its `tensorGemvNew`, for layouts of any rank.

The rounding bounds of `LawfulRoundingTensorRingOps` for these operations are in `Ring/ReduceChunkLemmas.lean`.
-/
