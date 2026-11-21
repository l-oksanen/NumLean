module

public import NumLean.Kernel.Lib.Internal.Update

/-!
# Updates in place through strided layouts: what they compute

The theorems about the kernels of `Lib/Update.lean` (`axpyS`, `scalS`, `mulS`, `axpySelfS`, `gemvS`, `gerS`), in
the namespace `Update.Lemmas`. They are declared and proved in `Lib/Internal/Update.lean`; the ones to use are

* what a work item stores, in every model: one slot (`axpyS_countAt`, `scalS_countAt`, `mulS_countAt`,
  `axpySelfS_countAt`, `gemvS_countAt`, `gerS_countAt`), at the destination `axpyS_destAt`, `scalS_destAt`,
  `mulS_destAt`, `axpySelfS_destAt`, `gemvS_destAt`, `gerS_destAt` (`yo + i ys`; for `gerS`, `Update.gerDest`), with
  the value `axpyS_valAt`, `scalS_valAt`, `axpySelfS_valAt`, `gemvS_valAt`, `gerS_valAt` (`mulS` has no value
  lemma: its value unfolds by `simp`);
* **independence**: `axpyS_independent`, `scalS_independent`, `axpySelfS_independent`, `gemvS_independent` when
  the stride of the destination is not zero (`scalS_independent` is the proof `Ops.scalAll` takes);
  `axpyS_independent_of_inj` for a destination layout that is injective on the work items; `gerS_independent` when
  the layout of the matrix is injective on the work items, which the row-major layout is
  (`gerDest_rowMajor_inj`);
* **in place**: `axpyS_inPlace`, `scalS_inPlace`, `mulS_inPlace`, `gemvS_inPlace`, `gerS_inPlace`: the launch may
  store into the buffer it reads (`StoreKernel.InPlace`), so `StoreKernel.runInPlace` can be called; they take
  `n : Grid` and no hypothesis on the strides. `axpySelfS_inPlace` (with `n : Nat`): the same when no source is a
  destination;
* `affine_inj`: positions `o + i s` with `s ≠ 0` determine `i`; `forLoop_fmaSum`: the loop of a fused sum is
  `Update.fmaSum`.
-/
