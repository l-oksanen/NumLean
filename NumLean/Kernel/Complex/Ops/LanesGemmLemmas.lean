module

public import NumLean.Kernel.Complex.Internal.LanesGemmOps

/-!
# The batched complex matrix product by tiles through NumLean's layouts: what it computes

The theorems about the operations of `Complex/Ops/LanesGemm.lean`. They are proved in
`Complex/Internal/LanesGemmOps.lean`, **each in every model** (no hypothesis on the scalars:
floats included) **and for every backend**:

* `Cx.Tile.Lemmas.tiled_eq`: the launch `Cx.tiled` of `cgemmTiled16` is the launch of the per-element kernel
  `cgemmK` (`ElemKernel.runArr`), for `N ≤ nb I J`: the same tensor of pairs;
* `Cx.RegB.Lemmas.regB_eq`: so is the launch `Cx.regB` of the register-blocked `cgemmRegB64`;
* `Cx.Lemmas.gemmD_eq`: so is `Cx.gemmD`, which takes one of the two (`Cx.regBPick`);
* `Ops.Lemmas.cgemmNewL_eq_cgemmNewR`: **`cgemmNewL conjA conjB alpha A amap B bmap
  = cgemmNewR conjA conjB alpha A amap B bmap`**;
* `Ops.Lemmas.cgemmL_eq_cgemmR`: **`cgemmL conjA conjB alpha beta A amap B bmap C cmap hc
  = cgemmR conjA conjB alpha beta A amap B bmap C cmap hc`**.

So every theorem about `cgemmNewR` and `cgemmR` (`Complex/Ops/ProductsLemmas.lean`: the entries `cgemmEntry`, the
`Vector` specifications, the equalities with `TensorRingOps` over `ℂ`) holds for `cgemmNewL` and `cgemmL` by
rewriting.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The product by tiles is the launch of `cgemmK`**: the same tensor, in every model and on every backend. The
entry `e` of both is `alpha` times the fold `Cx.mulSum` of the terms `op(A[b, i, k]) * op(B[b, k, j])`, `k < K`,
with `b = e / (I J)`, `i = e / J % I`, `j = e % J`. For `N ≤ nb I J`. -/
theorem Cx.Tile.Lemmas.tiled_eq (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) {N : Nat} (hN : N ≤ nb * (I * J)) :
    Cx.tiled conjA conjB nb I J K alpha A B N
      = (cgemmK conjA conjB).runArr ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) (Fin N) :=
  Cx.Tile.Internal.tiled_eq conjA conjB nb I J K alpha A B hN

/-- **The register-blocked product is the launch of `cgemmK`**: the same tensor, in every model and on every
backend (every entry is `alpha` times the left fold of the unfused products in the order of `k`). For
`N ≤ nb I J`. -/
theorem Cx.RegB.Lemmas.regB_eq (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) {N : Nat} (hN : N ≤ nb * (I * J)) :
    Cx.regB conjA conjB nb I J K alpha A B N
      = (cgemmK conjA conjB).runArr ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) (Fin N) :=
  Cx.RegB.Internal.regB_eq conjA conjB nb I J K alpha A B hN

/-- **The product on a device is the launch of `cgemmK`**, whichever kernel it takes. For `N ≤ nb I J`. -/
theorem Cx.Lemmas.gemmD_eq (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) {N : Nat} (hN : N ≤ nb * (I * J)) (tune : DeviceTune := {}) :
    Cx.gemmD conjA conjB nb I J K alpha A B N tune
      = (cgemmK conjA conjB).runArr ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) (Fin N) :=
  Cx.Internal.gemmD_eq conjA conjB nb I J K alpha A B hN tune

end Pairs

namespace Ops.Lemmas

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **`cgemmNewL` is `cgemmNewR`**: the same tensor, in every model (floats included) and on every backend. -/
theorem cgemmNewL_eq_cgemmNewR {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    cgemmNewL conjA conjB alpha A amap B bmap tune = cgemmNewR conjA conjB alpha A amap B bmap :=
  Internal.cgemmNewL_eq_cgemmNewR conjA conjB alpha A amap B bmap tune

/-- **`cgemmL` is `cgemmR`**: the same tensor, in every model (floats included) and on every backend. -/
theorem cgemmL_eq_cgemmR {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (tune : DeviceTune := {}) :
    cgemmL conjA conjB alpha beta A amap B bmap C cmap hc tune
      = cgemmR conjA conjB alpha beta A amap B bmap C cmap hc :=
  Internal.cgemmL_eq_cgemmR conjA conjB alpha beta A amap B bmap C cmap hc tune

end Ops.Lemmas

end NumLean.KernelLang
