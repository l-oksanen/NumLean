module

public import NumLean.Kernel.Ops.Internal.Once

/-!
# The updates in place with the numbers of a launch computed once: what they compute

The theorems about `axpyD`, `mulD` and `scalD` (`Ops/Once.lean`), in the namespace `Ops.Lemmas`. They are proved
in `Ops/Internal/Once.lean`; the ones to use:

* `axpyD_eq`: **`axpyD` is `axpyR`**, the same launch, in every model and on every backend: every theorem about
  `axpyR` (`Ops/AxpyLemmas.lean`) is one about `axpyD`;
* `mulD_eq`: **`mulD` is `mulR`** (`Ops/UpdateLemmas.lean`);
* `scalD_eq`: **`scalD` is `scalR`**, the same tensor, in every model (another kernel: `scalN` has the one
  buffer);
* `getElem_scalD`, `getElem_scalD_dest`, `getElem_scalD_other`: every entry of `scalD`, in every model.
-/
