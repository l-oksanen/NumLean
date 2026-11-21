module

public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.GemmBatch
public import NumLean.Kernel.Lib.GemmLemmas
public import NumLean.Kernel.Lib.Slice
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
* `gemmNewFast`, `gemmNewLoop` (with `gemmPart`), `gemmNew`: the same product by the register-blocked kernel
  `gemmRegStd` when there is no batch, or for every element of a batch of large matrices (`gemmLoopWorth`);
* `gemmR`: the product into a destination layout, `beta` given or not: the arguments of `tensorGemm`.

The theorems are in `Ops/GemmLemmas.lean`, proved in `Ops/Internal/Gemm.lean`: the entries of `gemmNewR` in every
model (`Lemmas.getElem_gemmNewR`), `gemmNew` is `gemmNewR` in every model (`Lemmas.gemmNew_eq`), and over `ℝ`
`gemmNewR` is NumLean's `tensorGemmNew` and `gemmR` is NumLean's `tensorGemm`
(`Lemmas.gemmNewR_eq_tensorGemmNew`, `Lemmas.gemmR_eq_tensorGemm`).

Proof obligation kept here, for `scalAll`: `Update.Lemmas.scalS_independent` (the launch of `scalS` is independent
when the stride is not zero). The other proofs the launches take are `Update.Lemmas.scalS_inPlace`
(`Lib/UpdateLemmas.lean`) and `Gemm.Lemmas.reg_independent` (`Lib/GemmLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### Proof obligations: the launch of `scalAll` is independent -/

/-- **`scalS` is independent** when the stride of the destination is not zero. (Proof obligation of
`Ops.scalAll`.) -/
theorem Update.Lemmas.scalS_independent {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (a : R) (yo ys : Int) (hys : ys ≠ 0) (y : BufView R .real) (n m : Nat) :
    scalS.Independent (R := R) (a, (yo, (ys, ()))) (y, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [scalS_countAt] at hs hs'
  rw [scalS_destAt, scalS_destAt] at he
  exact ⟨affine_inj hys he, by omega⟩

end NumLean.KernelLang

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
  gemmBatch.run ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
    (AnyBuf.ofTensor (Layout.gather A amap), (AnyBuf.ofTensor (Layout.gather B bmap), ()))
    (Fin (bs.prod (is.prod js)).numel)

end

/-! ### One matrix: the register-blocked product computes the same entries -/

/-- `y := a * y`, every entry, in place: one launch of `scalS`. -/
def scalAll {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] [KernelOps R] {m : Nat} (a : R) (y : R^[m]) : R^[m] :=
  scalS.runInPlace (a, (0, (1, ()))) (AnyBuf.ofTensor y, ()) m .here
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (Update.Lemmas.scalS_inPlace a 0 1 _ m m)

/-- The register-blocked product for one matrix: blocks of `128 x 128`, `8 x 8` entries per work item, steps of
`16` in `k`, vectors of `4`. -/
def gemmRegStd : Kernel := gemmReg 16 16 2 2 4 4

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The product without a batch, by the register-blocked kernel**: the operands are gathered, `gemmReg`
computes the product into `zero`, and the result is scaled by `alpha` in place. -/
def gemmNewFast {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (zero : R^[(bs.prod (is.prod js)).numel]) :
    R^[(bs.prod (is.prod js)).numel] :=
  scalAll alpha
    (gemmRegStd.run ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), ())))
      (AnyBuf.ofTensor (Layout.gather A amap), (AnyBuf.ofTensor (Layout.gather B bmap), ()))
      [(is.numel + 128 - 1) / 128, (js.numel + 128 - 1) / 128] zero
      (Gemm.Lemmas.reg_independent 16 16 2 2 4 4 (by decide) (by decide) _ _ _ _ _ _ _ _))

/-- The product of the batch element `b`, by the register-blocked kernel: the parts `b` of the gathered operands
are taken out (`sliceT`) and multiplied into `zeroB` (every entry is stored). -/
def gemmPart {na nb : Nat} (I J K : Nat) (GA : R^[na]) (GB : R^[nb]) (b : Nat) (zeroB : R^[I * J]) : R^[I * J] :=
  gemmRegStd.run ((I : Int), ((J : Int), ((K : Int), ())))
    (AnyBuf.ofTensor (sliceT (b * (I * K)) (I * K) GA), (AnyBuf.ofTensor (sliceT (b * (K * J)) (K * J) GB), ()))
    [(I + 128 - 1) / 128, (J + 128 - 1) / 128] zeroB
    (Gemm.Lemmas.reg_independent 16 16 2 2 4 4 (by decide) (by decide) _ _ _ _ _ _ _ _)

/-- **The batched product by the register-blocked kernel, one batch element after the other**: the operands are
gathered, every batch element is multiplied by `gemmReg` and put at its place of the result (`placeT`), and the
result is scaled by `alpha` in place. Four launches per batch element: for large matrices. -/
def gemmNewLoop {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (zero : R^[(bs.prod (is.prod js)).numel]) :
    R^[(bs.prod (is.prod js)).numel] :=
  let GA := Layout.gather A amap
  let GB := Layout.gather B bmap
  let zeroB : R^[is.numel * js.numel] := sliceT 0 (is.numel * js.numel) zero
  scalAll alpha ((List.range bs.numel).foldl
    (fun (P : R^[(bs.prod (is.prod js)).numel]) b =>
      placeT (b * (is.numel * js.numel)) (gemmPart is.numel js.numel ks.numel GA GB b zeroB) P) zero)

/-- A batch element is large enough for the register-blocked kernel to pay for its four launches: measured
(`lake exe rankBench 5 batch`), four products of `1024^3` are 4 times faster this way and 64 products of `128^3`
are 100 times slower. -/
def gemmLoopWorth (I J K : Nat) : Bool := decide (2 ^ 30 ≤ I * J * K)

/-- **The product through layouts of any rank**: the register-blocked kernel when there is no batch, or for
every element of a batch of large matrices; else the batched kernel that computes every entry by itself. The
same tensor in every model (`gemmNew_eq`). -/
def gemmNew {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (zero : R^[(bs.prod (is.prod js)).numel]) :
    R^[(bs.prod (is.prod js)).numel] :=
  if bs.numel = 1 then gemmNewFast alpha A amap B bmap zero
  else if gemmLoopWorth is.numel js.numel ks.numel then gemmNewLoop alpha A amap B bmap zero
  else gemmNewR alpha A amap B bmap

end

/-! ### Into a destination layout: `tensorGemm` -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The batched product into a destination layout**: what NumLean's `tensorGemm` takes (without the conjugation
flags). The fresh product (`gemmNew`), then one launch that puts it into `C` through `cmap`: overwriting for
`beta = none` (`C` is not read), `β * C + product` (fused, in place) for `beta = some β`. -/
def gemmR {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : R^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective)
    (zero : R^[(bs.prod (is.prod js)).numel]) : R^[cn] :=
  scatterOpt beta (gemmNew alpha A amap B bmap zero) C cmap hc

end

end NumLean.KernelLang.Ops
