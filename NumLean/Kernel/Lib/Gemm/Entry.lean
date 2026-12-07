/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.Lib.Gemm.TileC
public import NumLean.Kernel.Lib.Gemm.TileCLemmas
public import NumLean.Kernel.Lib.Prim
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.Launch

/-!
# The matrix product entry by entry, and the launches on flat matrices

**One entry per work item**: `alpha` times the fused fold of its terms in the order of `k` (`Update.fmaSum`). The
variants of the product and how they are related are in `Lib/Gemm.lean`.

* `gemmBatch`: `P[b, i, j] = alpha * ∑ₖ A[b, i, k] * B[b, k, j]` for row-major contiguous operands (`A` of
  `nb x I x K`, `B` of `nb x K x J`), one work item per entry of the row-major output of `nb x I x J`. It is the
  reference of the matrix product: `Ops.gemmNew` (`Kernel/Ops/Gemm.lean`) is one launch of it on the operands
  gathered through their layouts (`Layout.gather`), and a batch is no special case;
* `gemmBatch.built`: its kernel (`ElemKernel.toKernel`) as a constant, so that a launch hands the backend the same
  kernel object every time (`Kernel/Run/Cached.lean`);
* `gemmEntryA`: one matrix, `alpha` times the entry `(i, j)`, the indices read from the launch. The host runs it
  for the matrices smaller than a tile of `gemmTileC`.

**The launches on flat matrices** (the reference that the compiled launches of `Kernel/Host/Ops/Gemm.lean` are
proved equal to):

* `Gemm.entries I J K alpha A B`: one launch of `gemmEntryA`;
* `Gemm.tiledC tm tn I J K alpha A B`: one launch of `gemmTileC tm tn` (`Lib/Gemm/TileC.lean`) over the grid of
  `⌈J / tn⌉ x ⌈I / tm⌉` tiles, which store their entries into the product, for `0 < tm ≤ I` and `0 < tn ≤ J`. The
  proof the launch takes is `Gemm.Lemmas.tileC_independent` (`Lib/Gemm/TileCLemmas.lean`): for every size of
  tile, extents and grid, no two tiles store to one location.

The theorems are in `Lib/Gemm/EntryLemmas.lean`: `gemmBatch.Lemmas.evalAt_eq`, `gemmEntryA.Lemmas.evalAt_eq`,
`Gemm.Lemmas.getElem_entries`, `Gemm.Lemmas.getElem_tiledC`.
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

/-- **The kernel of `gemmBatch`** (`ElemKernel.toKernel`), built once: the same object at every launch. -/
def gemmBatch.built : Kernel := gemmBatch.toKernel

/-- `alpha` times the entry `(i, j)` of the product: the terms added in the order of `k`, each by one fused
multiply-add, then one product by `alpha`. -/
def gemmEntryA : ElemKernel .real :=
  kernel% (K : int) (alpha : real) [A, B] @[i < _I, j < J] =>
    let mut acc : real := 0
    for k in [0:K] do
      acc := fma(A[i * K + k], B[k * J + j], acc)
    return alpha * acc

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`alpha` times the product of two row-major matrices given flat, one entry per work item**: for the matrices
smaller than a tile. Its entries are `Gemm.Lemmas.getElem_entries`. -/
def Gemm.entries (I J K : Nat) (alpha : R) (A B : AnyBuf R .real) : Tensor R (Fin I × Fin J) :=
  gemmEntryA.run ((K : Int), (alpha, ())) (A, (B, ())) (Fin I × Fin J)

/-- **`alpha` times the product of two row-major matrices given flat, by tiles of `tm x tn` stored into the
product**: `A` is `I x K`, `B` is `K x J`; the entry `(i, j)` is at `i * J + j`. One launch of `gemmTileC`. For
`0 < tm ≤ I` and `0 < tn ≤ J`; its entries are `Gemm.Lemmas.getElem_tiledC`. -/
def Gemm.tiledC (tm tn I J K : Nat) (alpha : R) (A B : AnyBuf R .real) : Tensor R (Fin (I * J)) :=
  (gemmTileC tm tn).run ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
    [(J + tn - 1) / tn, (I + tm - 1) / tm] (Tensor.ofFn fun _ => 0)
    (Gemm.Lemmas.tileC_independent tm tn I J K _ _ alpha A.view B.view (I * J))

end

end NumLean.KernelLang
