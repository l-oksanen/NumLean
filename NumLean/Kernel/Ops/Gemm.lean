/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Run.ElemKernel

/-!
# The plain matrix product: `gemmNew`, `gemm`

What the batched matrix product of `tensorGemmNew` and `tensorGemm` means, as launches:

* `gemmNew alpha A amap B bmap`: `alpha * A[b] * B[b]` for every `b` of the batch, into a fresh row-major tensor.
  The operands are gathered to row-major (`Layout.gather`), and one launch of `gemmBatch` (`Lib/Gemm/Entry.lean`)
  computes an entry per work item, a fused sum over `k` in increasing order.
* `gemm alpha beta A amap B bmap C cmap hc`: that product put into `C` through the layout `cmap`, overwriting
  (`beta = none`) or added to `β * C` (`scatterOpt`, `Ops/Update.lean`).

The host specification `Host.tensorRingOpsSpec` (`Host/Ring.lean`) has these two as its methods. A device runs
the same product by register-blocked tiles, `gemmNewByBlocks tune` and `gemmByBlocks` (`Ops/GemmBlocks.lean`),
equal to `gemmNew` and `gemm` in every model (`Ops.Lemmas.gemmNewByBlocks_eq_gemmNew`, `gemmByBlocks_eq_gemm`).

The theorems are in `Ops/GemmLemmas.lean`, proved in `Ops/Internal/Gemm.lean`: every entry in every model
(`Lemmas.getElem_gemmNew`), and over `ℝ` the equalities with `tensorGemmNew` and `tensorGemm`. There are no
theorems here.

Compiled counterpart: `Host.gemmNewByTiles`, `Host.gemmByTiles` (`Host/Ops/Gemm.lean`: a tile of the product per
work item), joined by `Host.Lemmas.gemmNewByTiles_eq`, `gemmByTiles_eq`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The batched product through layouts of any rank**, into a fresh row-major tensor, by the gathered operands
and one launch of `gemmBatch` (an entry of the product per work item): what NumLean's `tensorGemmNew` takes. -/
@[jit_unfold]
def gemmNew {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : R^[(bs.prod (is.prod js)).numel] :=
  gemmBatch.run (K := gemmBatch.built) ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
    (AnyBuf.ofTensor (Layout.gather A amap), (AnyBuf.ofTensor (Layout.gather B bmap), ()))
    (Fin (bs.prod (is.prod js)).numel)

/-- **The batched product into a destination layout**: the fresh product `gemmNew`, then one launch that puts it
into `C` through `cmap` (`scatterOpt`): what NumLean's `tensorGemm` takes. -/
@[jit_unfold]
def gemm {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : R^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : R^[cn] :=
  scatterOpt beta (gemmNew alpha A amap B bmap) C cmap hc

end NumLean.KernelLang.Ops
