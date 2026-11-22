module

public import NumLean.Kernel.Ops.Internal.Gemm

/-!
# `tensorGemmNew` and `tensorGemm` through NumLean's layouts of any rank: what they compute

The theorems about `gemmNew` and `gemm` (`Ops/Gemm.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Gemm.lean`:

* `getElem_gemmNew`: **in every model**, the entry of `gemmNew` at the row-major position `g` is `alpha` times the
  fused fold over `k` (`Update.fmaSum`) of the products of the entries of the operands, gathered through their
  layouts: the same for every tile and either kind of loads;
* `gemmNew_eq_tensorGemmNew`: **over `ℝ`, `gemmNew` is NumLean's `tensorGemmNew`**, for layouts over groups of axes
  of any rank and any batch;
* `gemm_eq_tensorGemm`: **over `ℝ`, `gemm` is NumLean's `tensorGemm`**, `beta` given or not;
* `getElem_scalAll`, `fmaSum_real`, `fmaSum_congr`, `entry_eq_fmaSum`, `lt_grid`, `pos_plainD`, `read_operandD`,
  `getElem_gemmLaunchD`, `getElem_gemmRunD` (declared in `Ops/Internal/Gemm.lean`): the entries of `scalAll`, the
  fused fold, the grids and the operands of the launches.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **The entries of `gemmNew`, in every model**: `alpha` times the fused fold over `k` of the products of the
entries of the operands gathered through their layouts. -/
theorem getElem_gemmNew {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (wide : Bool) (g : Fin (bs.prod (is.prod js)).numel) :
    (gemmNew alpha A amap B bmap wide)[g]
      = alpha * Update.fmaSum
          (fun k => (AnyBuf.ofTensor (Layout.gather A amap)).view.read
            (((g.val / (is.numel * js.numel) * (is.numel * ks.numel) + g.val / js.numel % is.numel * ks.numel + k : Nat) : Int)))
          (fun k => (AnyBuf.ofTensor (Layout.gather B bmap)).view.read
            (((g.val / (is.numel * js.numel) * (ks.numel * js.numel) + k * js.numel + g.val % js.numel : Nat) : Int)))
          ks.numel := by
  rw [Internal.gemmNew_eq alpha A amap B bmap wide]
  exact Internal.getElem_gemmNewRef alpha A amap B bmap g

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- **Over `ℝ`, `gemmNew` is NumLean's `tensorGemmNew`**, for layouts over groups of axes of any rank, any batch
and either width of the tiles. -/
theorem gemmNew_eq_tensorGemmNew {an bn : Nat} (alpha : ℝ) (A : ℝ^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (wide : Bool := false) :
    gemmNew alpha A amap B bmap wide = TensorRingOps.tensorGemmNew (Ks := Rs) false false alpha A amap B bmap :=
  (Internal.gemmNew_eq alpha A amap B bmap wide).trans (Internal.gemmNewRef_eq_tensorGemmNew alpha A amap B bmap)

/-- **Over `ℝ`, `gemm` is NumLean's `tensorGemm`**: for layouts over groups of axes of any rank, any batch, and
`beta` given or not. -/
theorem gemm_eq_tensorGemm {an bn cn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : ℝ^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (wide : Bool := false) :
    gemm alpha beta A amap B bmap C cmap hc wide
      = TensorRingOps.tensorGemm (Ks := Rs) false false alpha beta A amap B bmap C cmap hc :=
  (Internal.gemm_eq alpha beta A amap B bmap C cmap hc wide).trans
    (Internal.gemmRef_eq_tensorGemm alpha beta A amap B bmap C cmap hc)

end Real

end NumLean.KernelLang.Ops.Lemmas
