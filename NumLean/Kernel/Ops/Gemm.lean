module

public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Run.ElemKernel

/-!
# `tensorGemmNew` and `tensorGemm` through NumLean's layouts of any rank

What the batched matrix product means, as launches:

* `gemmNew alpha A amap B bmap`: `alpha * A[b] * B[b]` for every `b` of the batch, into a fresh row-major tensor.
  The operands are gathered to row-major (`Layout.gather`), and one launch of `gemmBatch` (`Lib/Gemm/Entry.lean`)
  computes an entry per work item, a fused sum over `k` in increasing order.
* `gemm alpha beta A amap B bmap C cmap hc`: that product put into `C` through the layout `cmap`, overwriting
  (`beta = none`) or added to `β * C` (`scatterOpt`, `Ops/Update.lean`).

Faster launches of the same product, each equal to `gemmNew` bit for bit:

* on a device, `gemmNewByBlocks tune` and `gemmByBlocks` (`Ops/GemmBlocks.lean`: register-blocked tiles in shared
  memory; `Ops.Lemmas.gemmNewByBlocks_eq_gemmNew`);
* on the host, `Host.gemmNewByTiles` and `Host.gemmByTiles` (`Host/Ops/Gemm.lean`: a tile per work item, compiled
  to C; `Host.Lemmas.gemmNewByTiles_eq`).

The theorems are in `Ops/GemmLemmas.lean`, proved in `Ops/Internal/Gemm.lean`: every entry in every model
(`Lemmas.getElem_gemmNew`), and over `ℝ` the equalities with `tensorGemmNew` and `tensorGemm`. There are no
theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The batched product through layouts of any rank**, into a fresh row-major tensor, by the gathered operands
and one launch of `gemmBatch` (an entry of the product per work item): what NumLean's `tensorGemmNew` takes. -/
def gemmNew {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : R^[(bs.prod (is.prod js)).numel] :=
  gemmBatch.run (K := gemmBatch.built) ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
    (AnyBuf.ofTensor (Layout.gather A amap), (AnyBuf.ofTensor (Layout.gather B bmap), ()))
    (Fin (bs.prod (is.prod js)).numel)

/-- **The batched product into a destination layout**: the fresh product `gemmNew`, then one launch that puts it
into `C` through `cmap` (`scatterOpt`): what NumLean's `tensorGemm` takes. -/
def gemm {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : R^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : R^[cn] :=
  scatterOpt beta (gemmNew alpha A amap B bmap) C cmap hc

end NumLean.KernelLang.Ops
