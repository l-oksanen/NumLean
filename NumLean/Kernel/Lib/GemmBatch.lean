module

public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Notation.Kernel

/-!
# The batched matrix product, entry by entry

`gemmBatch`: `P[b, i, j] = alpha * ∑ₖ A[b, i, k] * B[b, k, j]` for row-major contiguous operands
(`A` of `nb x I x K`, `B` of `nb x K x J`), one work item per entry of the row-major output of `nb x I x J`. The
sum is the fused fold in the order of `k`, from `0` (`Update.fmaSum`): the same fold as the entry of the tiled and
of the register-blocked product (`Gemm.entry`), which compute one matrix faster and to the same bits.

It is the product behind `tensorGemm` for every layout: the operands are gathered through their layouts
(`Layout.gather`), and a batch is no special case.

The theorems are in `Lib/GemmBatchLemmas.lean`, proved in `Lib/Internal/GemmBatch.lean`.

`gemmBatch.built` is the kernel of `gemmBatch` (`ElemKernel.toKernel`) as a constant, built once: a launch with
`gemmBatch.run … (K := gemmBatch.built)` hands the backend the same kernel object every time.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The batched matrix product**: the work item `gid = (b I + i) J + j` computes `alpha` times the fused fold
of `A[b, i, k] * B[b, k, j]` in the order of `k`. -/
def gemmBatch : ElemKernel .real := kernel% (I J K : int) (alpha : real) [A, B] =>
  let b := gid / (I * J)
  let i := (gid / J) % I
  let j := gid % J
  let mut acc : real := 0
  for k in [0:K] do
    acc := fma(A[b * (I * K) + i * K + k], B[b * (K * J) + k * J + j], acc)
  return alpha * acc

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `ElemKernel.toKernel` builds a new one at every
call. `X.built` is the kernel of `X` as one object: a launch is `X.run … (K := X.built)`, which is `X.run …` by
`rfl`. -/

/-- **The kernel of `gemmBatch`** (`ElemKernel.toKernel`), built once: the same object at every launch. -/
def gemmBatch.built : Kernel := gemmBatch.toKernel

end NumLean.KernelLang
