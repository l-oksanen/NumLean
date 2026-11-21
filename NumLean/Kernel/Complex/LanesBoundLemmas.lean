module

public import NumLean.Kernel.Complex.Internal.LanesBound

/-!
# The error of a complex lane reduction: the theorems

The theorems about the values of the complex lane reductions (`Complex/Lib/Lanes.lean`: `Cx.reduce2`, `Cx.tree`,
`Cx.laneAdd`, `Cx.laneMulAdd`) read as complex numbers (`Cx.toC`, `Complex/LanesBound.lean`), in the namespace
`Cx.Internal`. They are proved in `Complex/Internal/LanesBound.lean`; the ones to use, for a real scalar with
`LawfulRoundingROps` where adding a zero is exact (`AddZeroExact`):

* `reduce2_sum_error_le`: **the two launches of a sum** of `n` pairs err, in norm, by at most
  `γ (n - 1) Σ ‖rdᵢ‖`, for every number of groups;
* `reduce2_dot_error_le`: **the two launches of a sum of `n` products** `op(xᵢ) * yᵢ` (unfused; `op` conjugates
  when the flag is set) err by at most `√2 γ (n + 1) Σ ‖xᵢ‖ ‖yᵢ‖ + cdotAbsErr R n`, for a complex scalar over
  `R` that computes on pairs (`ComplexPairArith`) with `LawfulRoundingRCOps`;
* `tree_dot_error_le`: the same bound for one tree over the lanes of the `n` products (a row of a
  matrix-vector product);
* `norm_affine_mul_error_le_of_approx`, `norm_scaled_mul_error_le_of_approx`: `α * D + β * y` and `α * D` for a
  computed `D` within that bound of `S`: the bounds of the fields `tensorGemv_error_le`,
  `tensorGemvNew_error_le` of `LawfulRoundingComplexTensorRingOps`, for any summation order;
* `toComplex_ofPair`, `isFinite_ofPair` (for `ComplexPairOps`), `toC_toPair`: the scalar of a pair and the pair
  of a scalar represent the same complex number;
* `ProdBound.add`, `ProdBound.addClosed`: the invariant `Cx.ProdBound` of a part of a sum of unfused products is
  kept by additions; `mul_re_leaf`, `mul_im_leaf`: a part of one product has it;
* `re_reduce2`, `im_reduce2`, `re_laneAdd`, `im_laneAdd`, `re_laneMulAdd`, `im_laneMulAdd`: the parts of the
  values on pairs are the real reductions of the parts (`real2`: the two launches as a function of the lane
  values, with `real2_bound`).
-/
