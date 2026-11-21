module

public import NumLean.Kernel.Lib.Internal.Update

/-!
# Updates in place through strided layouts: what they compute

The theorems about the kernels of `Lib/Update.lean` (`axpyS`, `scalS`, `mulS`, `axpySelfS`, `gemvS`, `gerS`), in
the namespace `Update.Lemmas`. They are proved in `Lib/Internal/Update.lean`; the ones to use are, for each
kernel `k`:

* `k_countAt`, `k_destAt`, `k_valAt`: the number of slots (one), the destination and the value of a work item, in
  every model (`scalS_destAt`, `scalS_valAt`: `scalS` stores `a * y[yo + i ys]` at `yo + i ys`);
* `k_independent`: the launch is independent (when the stride of the destination is not zero, as in
  `scalS_independent`, the proof `Ops.scalAll` takes; `axpyS_independent_of_inj` for an injective layout; for
  `gerS` when the layout of the matrix is injective on the work items, which the row-major layout is:
  `gerDest_rowMajor_inj`);
* `k_inPlace`: the launch may store into the buffer it reads (`StoreKernel.InPlace`), so `StoreKernel.runInPlace`
  can be called. For `axpySelfS` no source may be a destination.

`affine_inj`: positions `o + i s` with `s ≠ 0` determine `i`; `forLoop_fmaSum`: the loop of a fused sum is
`Update.fmaSum`.
-/
