module

public import NumLean.Kernel.Ops.Internal.Gemm

/-!
# The batched matrix product through NumLean's layouts of any rank: what it computes

The theorems about the operations of `Ops/Gemm.lean`, in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/Gemm.lean`; the ones to use:

* `getElem_gemmNewR`: **in every model**, the entry of `gemmNewR` at the row-major position `g` is `alpha` times
  the fused fold over `k` (`Update.fmaSum`) of the products of the gathered entries;
* `gemmNewR_eq_tensorGemmNew`: **over `ℝ`, `gemmNewR` is NumLean's `tensorGemmNew`**, for layouts over groups of
  axes of any rank;
* `gemmNew_eq` (with `gemmNewFast_eq`, `gemmNewLoop_eq`): **in every model**, the register-blocked products give
  the tensor of `gemmNewR`, entry by entry;
* `gemmR_eq_tensorGemm`: **over `ℝ`, `gemmR` is NumLean's `tensorGemm`**, for any batch and `beta` given or not;
* `getElem_scalAll`: the entries of `scalAll a y` are `a * y[j]`, in every model;
* `getElem_gemmPart`: the entries of the product of one batch element, in every model;
* `fmaSum_real`, `fmaSum_congr`: over `ℝ` the fused fold is the sum of the products, and in every model it depends
  on its terms below the count only.
-/
