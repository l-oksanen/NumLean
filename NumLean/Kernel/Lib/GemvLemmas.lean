module

public import NumLean.Kernel.Lib.Internal.Gemv

/-!
# The matrix-vector product as a per-element kernel: what it computes

The theorem about `gemv` (`Lib/Gemv.lean`), proved in `Lib/Internal/Gemv.lean`:

* `Gemv.Lemmas.evalAt_eq`: the work item `i` of `gemv` computes `0 + A[i, 0] x[0] + A[i, 1] x[1] + …`, the `K`
  terms in the order of `k` (`accSum`), in every model: on the floats this fixes the bits.

With `ElemKernel.Lemmas.getElem_run` (`Run/ElemKernelLemmas.lean`) it gives the entries of a launch.
-/

@[expose] public section

namespace NumLean.KernelLang

end NumLean.KernelLang
