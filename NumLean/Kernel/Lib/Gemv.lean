module

public import NumLean.Kernel.Notation.Kernel

/-!
# The matrix-vector product as a per-element kernel

`gemv`: `y = A x` for an `I x K` matrix `A` (row-major, flat) and a vector `x` of `K`. The work item `i` of a
launch over `I` computes the entry `i`: the terms `A[i, k] * x[k]` added in the order of `k`, from `0`.

`Gemv.Lemmas.evalAt_eq` (`Lib/GemvLemmas.lean`, proved in `Lib/Internal/Gemv.lean`) says so in every model. A
launch is `ElemKernel.run` (`Run/ElemKernel.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The matrix-vector product: the work item `gid` is the row; `K` is the length of a row. -/
def gemv : ElemKernel .real := kernel% (K : int) [A, x] =>
  let mut acc : real := 0
  for k in [0:K] do
    acc := acc + A[gid * K + k] * x[k]
  return acc

end NumLean.KernelLang
