/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.GemmTiles

/-!
# The matrix product by tiles: it is the plain product

The theorems about the operations of `Ops/GemmTiles.lean`, in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/GemmTiles.lean`. Every equality is in every model, for every tuning `t` and every machine `m`:

* **`gemmNewByTiles_eq`, `gemmByTiles_eq`**: the product by tiles is `Ops.gemmNew`, `Ops.gemm`. So the theorems about those (over
  `ℝ` NumLean's `tensorGemmNew` and `tensorGemm`, the rounding bounds) hold for the tiles;
* `getElem_tiledAuto`: the entries of the tiles of a batch, packed or not;
* `read_matSource`: the operand as the tiles read it is the operand;
* `putProduct_eq`: putting a fresh product into its destination is `Ops.scatterOpt`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The tiles of `tiledAuto` give the entries of the products**, packed or not, `B` in place or not: the entry `(i, j)` of the
product `b` is `alpha` times the fused fold over `k` of `A` at `ao + b ab + i ar + k ac` and `B` at `bo + b bb + k br + j bc`. -/
theorem getElem_tiledAuto (t : GemmTune) (m : GemmMachine) (T : GemmTile) (NB I J K : Nat) (hf : T.tm ≤ I ∧ T.tn ≤ J)
    (alpha : R) (A : AnyBuf R .real) (ao ab ar ac : Int) (B : AnyBuf R .real) (bo bb br bc : Int) (b : Fin NB)
    (i : Fin I) (j : Fin J) :
    (tiledAuto t m T NB I J K hf alpha A ao ab ar ac B bo bb br bc)[(⟨b.val * (I * J) + (i.val * J + j.val),
        Gemm.Lemmas.batch_pos_lt b.isLt i.isLt j.isLt⟩ : Fin (NB * (I * J)))]
      = alpha * Update.fmaSum (fun k => A.view.read (ao + (b.val : Int) * ab + (i.val : Int) * ar + (k : Int) * ac))
          (fun k => B.view.read (bo + (b.val : Int) * bb + (k : Int) * br + (j.val : Int) * bc)) K :=
  Internal.getElem_tiledAuto t m T NB I J K hf alpha A ao ab ar ac B bo bb br bc b i j

/-- **The operand as the tiles read it is the operand**: inside the shape, the buffer of `matSource` read at
`o + b sb + x sx + y sy` is the row-major buffer of the operand read at its row-major position `b (X Y) + x Y + y`. -/
theorem read_matSource {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py} {n : Nat}
    (xs : R^[n]) (l : Layout (.prod gb (.prod gx gy)) h(n)) (keep : Nat × Nat × Nat → Bool) (b x y : Nat)
    (hb : b < gb.numel) (hx : x < gx.numel) (hy : y < gy.numel) :
    (matSource xs l keep).1.view.read ((matSource xs l keep).2.1 + (b : Int) * (matSource xs l keep).2.2.1
        + (x : Int) * (matSource xs l keep).2.2.2.1 + (y : Int) * (matSource xs l keep).2.2.2.2)
      = (operandD xs l).view.read (((b * (gx.numel * gy.numel) + x * gy.numel + y : Nat) : Int)) :=
  Internal.read_matSource xs l keep b x y hb hx hy

/-- Putting a fresh product into its destination is `scatterOpt`. -/
theorem putProduct_eq {q : Rank} {shape : Shape q} {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : putProduct beta P C cmap hc = scatterOpt beta P C cmap hc :=
  Internal.putProduct_eq beta P C cmap hc

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **The product by tiles is `Ops.gemmNew`**: the same tensor for every shape, layout and batch. -/
theorem gemmNewByTiles_eq (t : GemmTune) (m : GemmMachine) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNewByTiles t m alpha A amap B bmap = gemmNew alpha A amap B bmap :=
  Internal.gemmNewByTiles_eq t m alpha A amap B bmap

/-- **The product into a destination layout by tiles is `Ops.gemm`**: the same tensor for every shape, layout, batch and
`beta`. -/
theorem gemmByTiles_eq (t : GemmTune) (m : GemmMachine) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    gemmByTiles t m alpha beta A amap B bmap C cmap hc = gemm alpha beta A amap B bmap C cmap hc :=
  Internal.gemmByTiles_eq t m alpha beta A amap B bmap C cmap hc

end NumLean.KernelLang.Ops.Lemmas
