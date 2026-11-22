module

public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.GemmBatch
public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Run.Tensor

/-!
# The batched matrix product through NumLean's layouts of any rank

`gemmNewR alpha A amap B bmap`: the arguments of NumLean's `tensorGemmNew` (without the conjugation flags, which
change nothing on a real scalar): the batched product `alpha * A[b] B[b]` of two operands given by layouts over
`bs x (is x ks)` and `bs x (ks x js)`, the four groups of axes being shapes of **any rank**, into the fresh
row-major tensor over `bs x (is x js)`. Three launches: the two operands are gathered through their layouts
(`Layout.gather`), then `gemmBatch`.

* `scalAll a y`: `y := a * y`, every entry, in place;
* `gemmR`: the product into a destination layout, `beta` given or not: the arguments of `tensorGemm`.

The theorems are in `Ops/GemmLemmas.lean`, proved in `Ops/Internal/Gemm.lean`: the entries of `gemmNewR` in every
model (`Lemmas.getElem_gemmNewR`), and over `ℝ` `gemmNewR` is NumLean's `tensorGemmNew` and `gemmR` is NumLean's
`tensorGemm` (`Lemmas.gemmNewR_eq_tensorGemmNew`, `Lemmas.gemmR_eq_tensorGemm`).

No proof obligation is kept here. The proofs the launches take are `Update.Lemmas.scalS_independent` (the launch
of `scalS` is independent when the stride is not zero) and `Update.Lemmas.scalS_inPlace` (`Lib/UpdateLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor


variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The batched product through layouts of any rank**, into a fresh row-major tensor: what NumLean's
`tensorGemmNew` takes. -/
def gemmNewR {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : R^[(bs.prod (is.prod js)).numel] :=
  gemmBatch.runWith gemmBatch.built rfl ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
    (AnyBuf.ofTensor (Layout.gather A amap), (AnyBuf.ofTensor (Layout.gather B bmap), ()))
    (Fin (bs.prod (is.prod js)).numel)

end

/-! ### Scaling in place -/

/-- `y := a * y`, every entry, in place: one launch of `scalS`. -/
def scalAll {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] [KernelOps R] {m : Nat} (a : R) (y : R^[m]) : R^[m] :=
  scalS.runInPlaceWith scalS.built rfl (a, (0, (1, ()))) (AnyBuf.ofTensor y, ()) m .here
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (Update.Lemmas.scalS_inPlace a 0 1 _ m m)

/-! ### Into a destination layout: `tensorGemm` -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The batched product into a destination layout**: what NumLean's `tensorGemm` takes (without the conjugation
flags). The fresh product (`gemmNewR`), then one launch that puts it into `C` through `cmap`: overwriting for
`beta = none` (`C` is not read), `β * C + product` (fused, in place) for `beta = some β`. -/
def gemmR {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : R^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : R^[cn] :=
  scatterOpt beta (gemmNewR alpha A amap B bmap) C cmap hc

end

end NumLean.KernelLang.Ops
