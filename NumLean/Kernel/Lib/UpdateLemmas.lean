module

public import NumLean.Kernel.Lib.Internal.Update

/-!
# Updates in place through strided layouts: what they compute

The theorems about the kernels of `Lib/Update.lean` (`axpyS`, `scalS`, `mulS`, `axpySelfS`, `gemvS`, `gerS`), in
the namespace `Update.Lemmas`. They are proved in `Lib/Internal/Update.lean`; the ones to use are, for each
kernel `k`:

* `k_destAt`, `k_valAt`: the destination and the value of a work item, in every model;
* `k_independent`: the launch is independent (when the stride of the destination is not zero; for `gerS` when
  the layout of the matrix is injective on the work items);
* `k_inPlace`: the launch may store into the buffer it reads (`StoreKernel.InPlace`), so `StoreKernel.runInPlace`
  can be called. For `axpySelfS` no source may be a destination.
-/
