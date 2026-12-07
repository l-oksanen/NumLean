/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.Prog

/-!
# The matrix product as a work-group program

`gemmTiled ts`: the product `C = A B` of an `I x K` and a `K x J` matrix (row-major, flat), computed by
work-groups of `ts * ts` work items that each own one entry of a `ts x ts` tile of `C`.

**No operation launches it.** It is the simplest work-group program of the product (shared memory, a barrier,
one entry per work item, no batch and no `alpha`): an example of the form, and a kernel of the tests of the code
generator and of the analyses. A device runs `gemmRegB` (`Lib/Gemm/RegB.lean`); the kernels of the product are
related in `Lib/Gemm.lean`.

For every tile of `ts` values of `k`, the group first stores the tiles of `A` and `B` it needs in two shared
arrays (zero outside the matrices), then every work item adds `As[ty, kk] * Bs[kk, tx]` for the `kk` of the tile
that are below `K`, in order, to its private sum. So every entry is the fold `acc + A[i, k] * B[k, j]` over
`k = 0, …, K - 1` in order, each term added by one fused multiply-add: `Gemm.entry`.

A work-group is a `ts x ts` square of work items and the launch is a grid of `⌈I / ts⌉ x ⌈J / ts⌉` groups: the
kernel reads its positions `(ty, tx)` and `(gy, gx)` from the device, and divides nothing.

The specification side is `Gemm.row`, `Gemm.col` and `Gemm.entry` (`Lib/Gemm.lean`). The theorems are in
`Lib/Gemm/TiledLemmas.lean`, in the namespace `Gemm.Lemmas`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The tiled product with tiles of `ts`: `I`, `J`, `K` are the extents, `A` is `I x K` and `B` is `K x J`,
row-major. A work-group is a `ts x ts` square of work items; the work item `(ty, tx)` of the group `(gy, gx)` owns
the output `(i, j) = (gy ts + ty, gx ts + tx)`. Launch it over a grid of `⌈I / ts⌉ x ⌈J / ts⌉` groups. -/
def gemmTiled (ts : Nat) : Kernel :=
  kernel% (I J K : int) [A, B] -> [C] shared [As[ts * ts], Bs[ts * ts]] items [ty < ts, tx < ts] groups [gy, gx] =>
    let i := gy * ↑(ts) + ty
    let j := gx * ↑(ts) + tx
    let mut acc : real := 0
    for t in [0 : (K + ↑(ts) - 1) / ↑(ts)] do
      -- the tiles of `A` and `B` for these `ts` values of `k`, zero outside the matrices
      As[lid] := select(i < I && t * ↑(ts) + tx < K, A[i * K + (t * ↑(ts) + tx)], 0.0)
      Bs[lid] := select(t * ↑(ts) + ty < K && j < J, B[(t * ↑(ts) + ty) * J + j], 0.0)
      syncgroup
      for kk in [0 : ↑(ts)] do
        if t * ↑(ts) + kk < K then
          acc := fma(As[ty * ↑(ts) + kk], Bs[kk * ↑(ts) + tx], acc)
    if i < I && j < J then
      C[i * J + j] := acc

derive_steps gemmTiled

end NumLean.KernelLang
