module

public import NumLean.Kernel.Complex.Internal.Strip

/-!
# The complex products by strips: what they compute

The theorems about the kernels and the launches of `Complex/Lib/Strip.lean`, in the namespace `Cx.Lemmas`. They
are proved in `Complex/Internal/Strip.lean`; the ones to use, each in every model:

* `cgemmStrip_evalAt_get`: the scalar `c` of the pair `n` of the strip of a work item of `cgemmStrip` is the
  scalar `c` of `Cx.mulSum` of the terms `conjIf conjA (A[r, k])` and `conjIf conjB (B[r / I, k, col0 + n])`,
  `k < K`: **the fold of `cgemmK`, unfused, in the order of `k`**;
* `cuntile_evalAt`: the work item `(r, j)` of `cuntile` is `alpha` times the pair of the strip `(r, j / tn)` at
  the position of `j`;
* `getElem_strips`: the scalars of the launch of the strips;
* `getElem_stripped`: **the entries of the product by strips**: `alpha` times the fold over `k` of
  `op(A[r, k]) * op(B[r / I, k, j])`;
* `stripped_eq`: **the product by strips is the launch of `cgemmK`** (`ElemKernel.runArr`), for `0 < tn ≤ J`: the
  same tensor, so every theorem about `Ops.cgemmNewP` (its entries, the `Vector` specification of
  `LawfulTensorRingOps`) holds for the strips;
* `forLoop_stripStep`, `getFlat_muladd`: the loop of the strips is the fold, scalar by scalar.

For the matrix-vector product:

* `cgemvStrip_evalAt_get`: the scalar `c` of the pair `m` of the strip of a work item of `cgemvStrip` is the
  scalar `c` of `Cx.mulSum` of the terms `conjIf conjA (A[row0 + m, k])` and `x[k]`, `k < K`: the fold of `cgemvK`;
* `cuntileV_evalAt`, `getElem_vstrips`;
* `vstripped_eq`: **the matrix-vector product by strips of rows is the launch of `cgemvK`**, for `0 < tm ≤ I`.
-/
