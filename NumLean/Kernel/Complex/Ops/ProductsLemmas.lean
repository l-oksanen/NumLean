module

public import NumLean.Kernel.Complex.Internal.Entries
public import NumLean.Kernel.Complex.Internal.Products
public import NumLean.Kernel.Complex.Internal.ProductsSpec

/-!
# Complex products and reductions through NumLean's layouts: what they compute

The theorems about the operations of `Complex/Ops/Products.lean`. They are proved in
`Complex/Internal/Products.lean`; the ones to use:

In the namespace `Cx.Lemmas`:

* `getElem_gather`, `read_gather`: the entries of a gathered layout; `getElem_outer`: the entries of the outer
  product;
* `mulSum_eq_toPair_foldl`, `sumN_eq_toPair_foldl`: the folds on pairs are the pairs of the left folds on the
  complex scalar (`ComplexPairArith`); `foldl_add_eq_sum`: a left fold of sums in a commutative monoid is the sum.

In the namespace `Ops.Lemmas`, **in every model** (for every complex scalar that computes on pairs, floats
included):

* `getElem_cupdRow`, `getElem_cscatterOpt`: every entry of an update from a row-major operand;
* `getElem_caxpySelfR`, `toVector_caxpySelfR`, `caxpySelfR_eq_tensorAxpySelf`: `caxpySelfR` in the form of
  NumLean's `getElem_tensorAxpySelf`, as the `Vector` specification, and as NumLean's method for a lawful
  instance;
* `getElem_cgerR`, `toVector_cgerR`, `cgerR_eq_tensorGer`: the same for `cgerR`;
* `getElem_cgemvNewR`, `getElem_cgemvR`: the entries of the matrix-vector product are `cgemvEntry` (`alpha` times
  the left fold of `op(A[amap (i, k)]) * x[xmap k]` over the columns in row-major order), plus `β * y[idx]` for
  `beta = some β`;
* `getElem_cgemmNewR`, `getElem_cgemmR`: the entries of the batched product are `cgemmEntry`;
* `cdotR_eq_spec`, `csumR_eq_spec`: the reductions are the left folds `cdotSpec`, `csumSpec`.

**The `Vector` specifications, in every model** (`Complex/Internal/ProductsSpec.lean`; these are the laws of
`LawfulTensorRingOps`, collected in `Cx.lawfulTensorRingOps`, `Complex/Instance.lean`):

* `toVector_cgemvR`, `toVector_cgemvNewR`, `toVector_cgemmR`, `toVector_cgemmNewR`: the products compute
  `Vector.tensorGemv`, `tensorGemvNew`, `tensorGemm`, `tensorGemmNew`;
* `cdotR_eq_vector_tensorDot`, `csumR_eq_vector_tensorSum`: the reductions compute `Vector.tensorDot`,
  `Vector.tensorSum`;
* `cgemvEntry_eq_foldl_entries`, `cgemmEntry_eq_foldl_entries`: the specifications as folds over the entries of
  NumLean's ranges; `Cx.Lemmas.entries_rowMajorIndex`, `entries_map_ofEntry`, `foldl_entries_eq_fin_foldl`
  (`Complex/Internal/Entries.lean`): the entries of `0...ns` are in row-major order, so a left fold over them is
  the left fold over the row-major positions.

**Over `ℂ`** (the exact model; the storages are any with `PairStorage ℝ ℂ Rs Ks`, the instance is `Array`):

* `cgemvEntry_eq_sum`, `cgemmEntry_eq_sum`: the specifications are the sums;
* `cgemvNewR_eq_tensorGemvNew`, `cgemvR_eq_tensorGemv`, `cgemmNewR_eq_tensorGemmNew`, `cgemmR_eq_tensorGemm`,
  `cdotR_eq_tensorDot`, `csumR_eq_tensorSum`: **the operations are NumLean's `TensorRingOps` methods**, for
  layouts of any rank, every conjugation flag, any batch, and `beta` given or not.
-/
