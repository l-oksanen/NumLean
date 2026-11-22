module

public import NumLean.Kernel.Complex.Lib.LanesGemmLemmas
public import NumLean.Kernel.Complex.Lib.LanesGemm
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Run.Tensor

/-!
# The batched complex matrix product through NumLean's layouts, by tiles

The operations `cgemmNewR` and `cgemmR` of `Complex/Ops/Products.lean` with the tiled kernel `cgemmTiled16`
(`Complex/Lib/LanesGemm.lean`) in place of the per-element kernel `cgemmK`: the work of a `16 x 16` tile of the
product is shared by a work-group of `256` work items, which stage the tiles of the operands in shared arrays.

* `Cx.tiled conjA conjB nb I J K alpha A B N`: **one launch of `cgemmTiled16`** over the grid of
  `nb x ⌈I / 16⌉ x ⌈J / 16⌉` groups into a fresh flat output (`Kernel.runNew`), read as `N` pairs. It is the
  launch of `cgemmK` (`Cx.Tile.Lemmas.tiled_eq`);
* `cgemmNewLP`, `cgemmNewL conjA conjB alpha A amap B bmap`: the fresh batched product, the arguments of
  `tensorGemmNew`. **Three launches**: the two operands are gathered through their layouts (`Cx.gather`, as
  `cgemmNewR` does), then `cgemmTiled16` with `alpha` as its parameter and every batch element in the one launch;
* `cgemmL conjA conjB alpha beta A amap B bmap C cmap hc`: the product into a destination layout, the arguments
  of `tensorGemm`. **Four launches**: the three of the fresh product, then the update `Ops.cscatterOpt`.

The theorems are listed in `Complex/Ops/LanesGemmLemmas.lean` and proved in `Complex/Internal/LanesGemmOps.lean`:
**the operations are `cgemmNewR` and `cgemmR`, in every model** (`Ops.Lemmas.cgemmNewL_eq_cgemmNewR`,
`Ops.Lemmas.cgemmL_eq_cgemmR`): every entry is the left fold of `cgemmK`, floats included.

No theorem is kept here: the proof the launch takes is `Cx.Tile.Lemmas.independent`
(`Complex/Lib/LanesGemmLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The batched complex product of row-major operands by tiles of `16`**, as `N` pairs: one launch of
`cgemmTiled16 conjA conjB` over the grid of `nb x ⌈I / 16⌉ x ⌈J / 16⌉` groups, into a fresh flat output of `2 N`
scalars. For `N = nb I J` every entry is stored. -/
def Cx.tiled (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2))
    (N : Nat) : Tensor (SmallTensor R h(2)) (Fin N) :=
  Cx.pairsOfFlat ((cgemmTiled16 conjA conjB).runNew ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
    [nb, (I + 16 - 1) / 16, (J + 16 - 1) / 16] (N * 2)
    (Cx.Tile.Lemmas.independent conjA conjB 16 I J K nb _ _ alpha _ _ (N * 2)))

end Pairs

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The fresh batched product by tiles, as a row-major buffer of `real[2]` over `bs x (is x js)`: the operands are
gathered, then one launch of `cgemmTiled16`. -/
def cgemmNewLP {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor (SmallTensor R h(2)) (Fin (bs.prod (is.prod js)).numel) :=
  Cx.tiled conjA conjB bs.numel is.numel js.numel ks.numel (Cx.toPair alpha)
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) A) amap))
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) B) bmap)) (bs.prod (is.prod js)).numel

/-- **The fresh batched complex matrix product `alpha * op(A[b]) op(B[b])` by tiles**, row-major over
`bs x (is x js)`: what NumLean's `tensorGemmNew` takes. It is `cgemmNewR` (`Lemmas.cgemmNewL_eq_cgemmNewR`).
Three launches. -/
def cgemmNewL {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  Cx.ofPairs (cgemmNewLP conjA conjB alpha A amap B bmap)

/-- **`C[b] := alpha * op(A[b]) op(B[b]) + beta * C[b]` on complex tensors through layouts of any rank, by
tiles**: what NumLean's `tensorGemm` takes. The fresh product, then one update that puts it into `C` through
`cmap`. It is `cgemmR` (`Lemmas.cgemmL_eq_cgemmR`). Four launches. -/
def cgemmL {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : Tensor K (Fin cn) :=
  cscatterOpt beta (cgemmNewLP conjA conjB alpha A amap B bmap) C cmap hc

end Ops

end NumLean.KernelLang
