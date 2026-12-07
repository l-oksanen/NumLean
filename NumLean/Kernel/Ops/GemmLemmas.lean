/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.Gemm

/-!
# The matrix product, plain and by blocks: what they compute

The theorems about the plain product `gemmNew`, `gemm` (`Ops/Gemm.lean`) and about the product by blocks
`gemmNewByBlocks`, `gemmByBlocks` (`Ops/GemmBlocks.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Gemm.lean`.

The plain product:

* `getElem_gemmNew`: in every model, the entry of `gemmNew` at the row-major position `g` is `alpha` times the
  fused fold over `k` (`Update.fmaSum`) of the products of the entries of the operands, gathered through their
  layouts;
* `gemmNew_eq_tensorGemmNew`, `gemm_eq_tensorGemm`: over `ℝ` they are NumLean's `tensorGemmNew` and
  `tensorGemm`, for layouts over groups of axes of any rank, any batch, `beta` given or not.

The product by blocks:

* `gemmNewByBlocks_eq_gemmNew`, `gemmByBlocks_eq_gemm`: **it is the plain product** in every model, for every
  tile and every kind of loads;
* `getElem_gemmNewByBlocks`, `gemmNewByBlocks_eq_tensorGemmNew`, `gemmByBlocks_eq_tensorGemm`: hence the same
  entries, and over `ℝ` NumLean's methods;
* `read_operandD`, `getElem_gemmLaunchD`, `getElem_gemmRunD`: the operands and the entries of the launch of a
  tile.

Shared: `getElem_scalAll`, `fmaSum_real`, `fmaSum_congr`, `entry_eq_fmaSum`, `lt_grid`.

The rounding bounds of both are in `Ring/RoundingLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

/-! ### Proved in `Ops/Internal/Gemm.lean` -/

section

/-- Over `ℝ` the fused fold is the sum of the products. -/
theorem fmaSum_real (f g : Nat → ℝ) : ∀ n : Nat, Update.fmaSum f g n = ∑ k ∈ Finset.range n, f k * g k :=
  Internal.fmaSum_real f g

end

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The grid of `⌈n / b⌉` tiles of `b` covers `n`. -/
theorem lt_grid {n b i : Nat} (hb : 0 < b) (hi : i < n) : i < (n + b - 1) / b * b :=
  Internal.lt_grid hb hi

/-- The entries of `scalAll`. -/
theorem getElem_scalAll {m : Nat} (a : R) (y : R^[m]) (j : Fin m) : (scalAll a y)[j] = a * y[j] :=
  Internal.getElem_scalAll a y j

/-- The fold of the entry of a product is the fused sum of its terms. -/
theorem entry_eq_fmaSum (A B : BufView R .real) (J K i j : Nat) : ∀ n : Nat,
    Gemm.entry A B J K i j n
      = Update.fmaSum (fun k => A.read (((i * K + k : Nat) : Int))) (fun k => B.read (((k * J + j : Nat) : Int))) n :=
  Internal.entry_eq_fmaSum A B J K i j

omit [KernelOps R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The fused sum depends on its terms below the count only. -/
theorem fmaSum_congr {f g f' g' : Nat → R} : ∀ (n : Nat), (∀ k, k < n → f k = f' k ∧ g k = g' k) →
    Update.fmaSum f g n = Update.fmaSum f' g' n :=
  Internal.fmaSum_congr

/-- **Inside the shape, an operand passed to the product is read as its gathered tensor**: a plain layout selects
the entry `e` at the position `e`. -/
theorem read_operandD {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (e : Nat)
    (he : e < shape.numel) :
    (operandD xs xmap).view.read (e : Int) = (AnyBuf.ofTensor (Layout.gather xs xmap)).view.read (e : Int) :=
  Internal.read_operandD xs xmap e he

/-- **The entry `b (I J) + i J + j` of the launch of `gemmRegB`**, on a grid of `NB * GY` rows of groups: `alpha`
times the fold over `k` of the matrices of the batch element `b`, for `b < NB` and `(i, j)` inside the product and
inside the grid. -/
theorem getElem_gemmLaunchD (k : Kernel) (wy wx gm gn kv v : Nat) (al ex : Bool)
    (hk : k = gemmRegB wy wx gm gn kv v al ex) (hv : 0 < v) (hkv : 0 < kv) (I J K GY NB gxn : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0) (hex : ex = true → Gemm.ExactOK wy wx gm gn kv v I J K GY gxn)
    (alpha : R) (bA bB : AnyBuf R .real) (m : Nat)
    (b i j : Nat) (hb : b < NB) (hi : i < I) (hj : j < J) (hgi : i < GY * (wy * (gm * v)))
    (hgj : j < gxn * (wx * (gn * v))) (hd : b * (I * J) + i * J + j < m) :
    (gemmLaunchD k wy wx gm gn kv v al ex hk hv hkv I J K GY (NB * GY) gxn hal hex alpha bA bB m)[(⟨_, hd⟩ : Fin m)]
      = alpha * Gemm.entry (Gemm.drop bA.view (b * (I * K))) (Gemm.drop bB.view (b * (K * J))) J K i j K :=
  Internal.getElem_gemmLaunchD k wy wx gm gn kv v al ex hk hv hkv I J K GY NB gxn hal hex alpha bA bB m b i j hb hi
    hj hgi hgj hd

/-- **The entry `b (I J) + i J + j` of the product of `nb` matrices by any tile**, with the exact loads or not:
`alpha` times the fold over `k` of the matrices of the batch element `b`. -/
theorem getElem_gemmRunD (t : GemmTileD) (al : Bool) (I J K nb : Nat) (hal : al = true → K % 4 = 0 ∧ J % 4 = 0)
    (alpha : R) (bA bB : AnyBuf R .real) (m : Nat) (exact : Bool) (b i j : Nat) (hb : b < nb) (hi : i < I)
    (hj : j < J) (hd : b * (I * J) + i * J + j < m) :
    (gemmRunD t al I J K nb hal alpha bA bB m exact)[(⟨_, hd⟩ : Fin m)]
      = alpha * Gemm.entry (Gemm.drop bA.view (b * (I * K))) (Gemm.drop bB.view (b * (K * J))) J K i j K :=
  Internal.getElem_gemmRunD t al I J K nb hal alpha bA bB m exact b i j hb hi hj hd

end

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **The entries of `gemmNew`, in every model**: `alpha` times the fused fold over `k` of the products of the
entries of the operands gathered through their layouts. -/
theorem getElem_gemmNew {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (g : Fin (bs.prod (is.prod js)).numel) :
    (gemmNew alpha A amap B bmap)[g]
      = alpha * Update.fmaSum
          (fun k => (AnyBuf.ofTensor (Layout.gather A amap)).view.read
            (((g.val / (is.numel * js.numel) * (is.numel * ks.numel) + g.val / js.numel % is.numel * ks.numel + k : Nat) : Int)))
          (fun k => (AnyBuf.ofTensor (Layout.gather B bmap)).view.read
            (((g.val / (is.numel * js.numel) * (ks.numel * js.numel) + k * js.numel + g.val % js.numel : Nat) : Int)))
          ks.numel :=
  Internal.getElem_gemmNew alpha A amap B bmap g

/-- **The product by blocks on a device is the product**: `gemmNewByBlocks` is `gemmNew` in every model, for any
tile and either kind of loads (bit for bit on floats). -/
theorem gemmNewByBlocks_eq_gemmNew {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (tune : DeviceTune := {}) :
    gemmNewByBlocks alpha A amap B bmap tune = gemmNew alpha A amap B bmap :=
  Internal.gemmNewByBlocks_eq_gemmNew alpha A amap B bmap tune

/-- `gemmByBlocks` is `gemm` in every model. -/
theorem gemmByBlocks_eq_gemm {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (tune : DeviceTune := {}) :
    gemmByBlocks alpha beta A amap B bmap C cmap hc tune = gemm alpha beta A amap B bmap C cmap hc :=
  Internal.gemmByBlocks_eq_gemm alpha beta A amap B bmap C cmap hc tune

/-- **The entries of `gemmNewByBlocks`, in every model**: `alpha` times the fused fold over `k` of the products of the
entries of the operands gathered through their layouts. -/
theorem getElem_gemmNewByBlocks {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (tune : DeviceTune) (g : Fin (bs.prod (is.prod js)).numel) :
    (gemmNewByBlocks alpha A amap B bmap tune)[g]
      = alpha * Update.fmaSum
          (fun k => (AnyBuf.ofTensor (Layout.gather A amap)).view.read
            (((g.val / (is.numel * js.numel) * (is.numel * ks.numel) + g.val / js.numel % is.numel * ks.numel + k : Nat) : Int)))
          (fun k => (AnyBuf.ofTensor (Layout.gather B bmap)).view.read
            (((g.val / (is.numel * js.numel) * (ks.numel * js.numel) + k * js.numel + g.val % js.numel : Nat) : Int)))
          ks.numel := by
  rw [Internal.gemmNewByBlocks_eq_gemmNew alpha A amap B bmap tune]
  exact Internal.getElem_gemmNew alpha A amap B bmap g

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- **Over `ℝ`, `gemmNew` is NumLean's `tensorGemmNew`**, for layouts over groups of axes of any rank and any
batch. -/
theorem gemmNew_eq_tensorGemmNew {an bn : Nat} (alpha : ℝ) (A : ℝ^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNew alpha A amap B bmap = TensorRingOps.tensorGemmNew (Ks := Rs) false false alpha A amap B bmap :=
  Internal.gemmNew_eq_tensorGemmNew alpha A amap B bmap

/-- **Over `ℝ`, `gemm` is NumLean's `tensorGemm`**, `beta` given or not. -/
theorem gemm_eq_tensorGemm {an bn cn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : ℝ^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    gemm alpha beta A amap B bmap C cmap hc
      = TensorRingOps.tensorGemm (Ks := Rs) false false alpha beta A amap B bmap C cmap hc :=
  Internal.gemm_eq_tensorGemm alpha beta A amap B bmap C cmap hc

/-- **Over `ℝ`, `gemmNewByBlocks` is NumLean's `tensorGemmNew`**, for layouts over groups of axes of any rank, any
batch and every device tuning. -/
theorem gemmNewByBlocks_eq_tensorGemmNew {an bn : Nat} (alpha : ℝ) (A : ℝ^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (tune : DeviceTune := {}) :
    gemmNewByBlocks alpha A amap B bmap tune = TensorRingOps.tensorGemmNew (Ks := Rs) false false alpha A amap B bmap :=
  (Internal.gemmNewByBlocks_eq_gemmNew alpha A amap B bmap tune).trans (Internal.gemmNew_eq_tensorGemmNew alpha A amap B bmap)

/-- **Over `ℝ`, `gemmByBlocks` is NumLean's `tensorGemm`**: for layouts over groups of axes of any rank, any batch, and
`beta` given or not. -/
theorem gemmByBlocks_eq_tensorGemm {an bn cn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : ℝ^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (tune : DeviceTune := {}) :
    gemmByBlocks alpha beta A amap B bmap C cmap hc tune
      = TensorRingOps.tensorGemm (Ks := Rs) false false alpha beta A amap B bmap C cmap hc :=
  (Internal.gemmByBlocks_eq_gemm alpha beta A amap B bmap C cmap hc tune).trans
    (Internal.gemm_eq_tensorGemm alpha beta A amap B bmap C cmap hc)

end Real

end NumLean.KernelLang.Ops.Lemmas
