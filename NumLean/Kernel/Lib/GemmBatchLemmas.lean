module

public import NumLean.Kernel.Lib.Internal.GemmBatch

/-!
# The batched matrix product: what a work item computes

The theorem about `gemmBatch` (`Lib/GemmBatch.lean`), proved in `Lib/Internal/GemmBatch.lean`:

* `gemmBatch.Lemmas.evalAt_eq`: the work item `g` computes `alpha` times the fused fold (`Update.fmaSum`) of the `K`
  terms `A[b, i, k] * B[b, k, j]` in the order of `k`, for the entry `(b, i, j)` at the row-major position `g`, in
  every model. With `ElemKernel.Lemmas.getElem_run` (`Run/ElemKernelLemmas.lean`) it is the entry of the launch.
-/
