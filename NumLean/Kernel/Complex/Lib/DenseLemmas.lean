module

public import NumLean.Kernel.Complex.Internal.Dense

/-!
# Complex per-element kernels: what a work item computes

The theorems about the kernels of `Complex/Lib/Dense.lean`, in the namespace `Cx.Lemmas`. They are proved in
`Complex/Internal/Dense.lean`; the ones to use, each in every model:

* `cgatherN_evalAt`: the work item `e` of `cgatherN r` is `x.read (Axes.posZ … e)`;
* `couterK_evalAt`: `(alpha * u[g / J]) * v[g % J]` (`Cx.mul`);
* `cgemvK_evalAt`: `alpha` times `Cx.mulSum` of the terms `conjIf conjA (A[i K + k])` and `x[k]`, `k < K`;
* `cgemmK_evalAt`: `alpha` times `Cx.mulSum` of the terms `conjIf conjA (A[b (I K) + i K + k])` and
  `conjIf conjB (B[b (K J) + k J + j])` with `b = g / (I J)`, `i = g / J % I`, `j = g % J`;
* `cdotK_evalAt`: `Cx.mulSum` of the terms `conj (x[e])` and `y[e]`, `e < N`;
* `csumK_evalAt`: `Cx.sumN` of the entries `x[e]`, `e < N`;
* `forLoop_mulSum`, `forLoop_sumN`: the loops of the kernels are the folds `Cx.mulSum` and `Cx.sumN`;
  `mulSum_congr`, `sumN_congr`: a fold depends on its terms below the count only.
-/
