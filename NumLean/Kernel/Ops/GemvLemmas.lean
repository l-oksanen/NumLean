module

public import NumLean.Kernel.Ops.Internal.Gemv

/-!
# The matrix-vector product and the dot product through NumLean's layouts of any rank: what they compute

The theorems about the operations of `Ops/Gemv.lean`, in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/Gemv.lean`; the ones to use:

* `getElem_gemvRows`: **in every model**, the row `i` of `gemvRows` is the halving tree over the lanes of the row
  (`Reduce.rowLane`);
* `gemvRows_real`: over `ℝ` the row of the index `ti` is `∑ₖ A[amap (ti, k)] * x[xmap k]`;
* `gemvR_eq_tensorGemv`: **over `ℝ`, `gemvR` is NumLean's `tensorGemv`**, for layouts of any rank, `beta` given or
  not;
* `getElem_dotPartialsR`: **in every model**, the entry `g` of the first launch of `dotR` is the halving tree over
  the lane dot products of the group `g` (`Reduce.laneDotF`);
* `dot_posX`, `dot_posY`: the positions a lane computes for the row-major position `e` are the entries the two
  layouts send the index `fromFin e` to;
* `dotR_eq_tensorDot`: **over `ℝ`, `dotR` is NumLean's `tensorDot`**, for layouts of any shape and every number of
  groups `G > 0` (where `star` is the identity).
-/
