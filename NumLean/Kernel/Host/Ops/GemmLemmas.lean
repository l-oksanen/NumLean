/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.Gemm
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Host.Internal.GemmTiles
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Lib.Gemm.EntryLemmas
public import NumLean.Kernel.Lib.Gemm.PackedLemmas
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.UpdateLemmas

/-!
# The matrix product of the host, by tiles: it is the plain product `Ops.gemmNew`

The theorems about `Host/Ops/Gemm.lean`. The one to use:

* **`Host.Lemmas.gemmNewByTiles_eq`**: for any codes `L` and through any instance of `KernelOps R`,
  `Host.gemmNewByTiles L alpha A amap B bmap = Ops.gemmNew alpha A amap B bmap`: the same tensor, for every shape,
  layout and batch, whatever tiles ran. So the theorems about `Ops.gemmNew` hold for it: its entries in every
  model (`Ops.Lemmas.getElem_gemmNew`: `alpha` times the fused fold `Update.fmaSum` over `k`), over `ℝ` it is
  NumLean's `tensorGemmNew` (`Ops.Lemmas.gemmNew_eq_tensorGemmNew`), and the rounding bounds of `Ring/`, which
  are stated for that fold.

* **`Host.Lemmas.gemmByTiles_eq`**: `Host.gemmByTiles L alpha beta A amap B bmap C cmap hc
  = Ops.gemm alpha beta A amap B bmap C cmap hc` (with `Host.Lemmas.scatter_plain`: into a
  plain destination of the size of the product, without `beta`, the result is the product). Over `ℝ` this is
  NumLean's `tensorGemm` (`Ops.Lemmas.gemm_eq_tensorGemm`), and the rounding bound of `Ring/` holds for it.

The proofs of the launches of the tiles, of `matSource` and of the product are in `Host/Internal/GemmTiles.lean`.
What they stand on:

* `Layout.Lemmas.pos_plain` (`Run/LayoutLemmas.lean`): a plain layout sends the index at the row-major position
  `e` to the entry `e`;
* `Host.Ops.Lemmas.tiledC_eq`, `tiledCP_eq`, `entries_eq`: the compiled launches are `Gemm.tiledC`,
  `Gemm.tiledCP`, `Gemm.entries`; `Host.Ops.Lemmas.getElem_tiledAuto`: packed or not, the tiles give the entries
  of `Gemm.tiledC` (`Gemm.Lemmas.getElem_tiledCP`);
* `Host.Ops.Lemmas.read_rowMajorBuf`: inside the shape, the row-major buffer of an operand is read as its
  gathered tensor;
* `Host.Lemmas.gemmBatch_runHost_eq`: the launch of `gemmBatch` (a product with a batch) is `Ops.gemmNew`;
* `Host.Lemmas.flat_eq_gemmNew`, `Host.Lemmas.reindex_eq_gemmNew`: a matrix whose entries are `alpha` times
  the fused folds of the gathered operands (given flat, or over pairs of indices) is `Ops.gemmNew` without a
  batch;
* `Host.GemmCodes.Lemmas.pick_fits`: the tiles that are picked fit the matrix.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace Host

/-! ### The compiled launches are the launches of `Lib/Gemm/Entry.lean` -/

namespace Ops.Lemmas

variable [KernelOps R] {q : Rank} {shape : Shape q}

/-- The compiled `tiledC` is `Gemm.tiledC`. -/
theorem tiledC_eq (T : Tile R) (NB I J K : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : AnyBuf R .real) (team : Nat) :
    tiledC T NB I J K alpha ao ab ar ac bo bb bg br bq A B team
      = Gemm.tiledC T.tm T.tn NB I J K alpha ao ab ar ac bo bb bg br bq A B :=
  Ops.Internal.tiledC_eq T NB I J K alpha ao ab ar ac bo bb bg br bq A B team

/-- **The entries of the tiles on a row-major batch**: for tiles that fit the matrices, the entry `(i, j)` of the
product `b` is `alpha` times the fused fold over `k` of `A[b (I K) + i K + k]` and `B[b (K J) + k J + j]`. -/
theorem getElem_tiledRowMajor (T : Tile R) (NB I J K : Nat) (hI : T.tm ≤ I) (hJ : T.tn ≤ J) (alpha : R)
    (A B : AnyBuf R .real) (team : Nat) (b : Fin NB) (i : Fin I) (j : Fin J) :
    (tiledRowMajor T NB I J K alpha A B team)[(⟨b.val * (I * J) + (i.val * J + j.val),
        Gemm.Lemmas.batch_pos_lt b.isLt i.isLt j.isLt⟩ : Fin (NB * (I * J)))]
      = alpha * Update.fmaSum (fun k => A.view.read (((b.val * (I * K) + i.val * K + k : Nat) : Int)))
          (fun k => B.view.read (((b.val * (K * J) + k * J + j.val : Nat) : Int))) K := by
  unfold tiledRowMajor
  rw [tiledC_eq, Gemm.Lemmas.getElem_tiledC T.tm T.tn NB I J K T.tm_pos T.tn_pos hI hJ]
  congr 1
  refine KernelLang.Ops.Lemmas.fmaSum_congr _ fun k _ => ⟨?_, ?_⟩
  · congr 1
    push_cast
    ring
  · rw [Gemm.Lemmas.readB_inPlace]
    congr 1
    push_cast
    ring

/-- The compiled `packB` is `Gemm.packB`. -/
theorem packB_eq (T : Tile R) (NB J K : Nat) (bo bb br bc : Int) (B : AnyBuf R .real) (team : Nat) :
    packB T NB J K bo bb br bc B team = Gemm.packB T.tn NB J K bo bb br bc B :=
  Ops.Internal.packB_eq T NB J K bo bb br bc B team

/-- The compiled `tiledCP` is `Gemm.tiledCP`. -/
theorem tiledCP_eq (T : Tile R) (mb I J K : Nat) (alpha : R) (A : AnyBuf R .real) (bo br bc : Int)
    (B : AnyBuf R .real) (packTeam team : Nat) :
    tiledCP T mb I J K alpha A bo br bc B packTeam team = Gemm.tiledCP T.tm T.tn mb I J K alpha A bo br bc B :=
  Ops.Internal.tiledCP_eq T mb I J K alpha A bo br bc B packTeam team

/-- **The entries of the tiles of a batch on the panels of `B`**: for tiles that fit the matrices, the entry
`(i, j)` of the product `b` is `alpha` times the fused fold over `k` of `A` at `ao + b ab + i ar + k ac` and `B` at
`bo + b bb + k br + j bc`. -/
theorem getElem_tiledPanels (T : Tile R) (NB I J K : Nat) (hI : T.tm ≤ I) (hJ : T.tn ≤ J) (alpha : R)
    (A : AnyBuf R .real) (ao ab ar ac : Int) (B : AnyBuf R .real) (bo bb br bc : Int) (packTeam team : Nat)
    (b : Fin NB) (i : Fin I) (j : Fin J) :
    (tiledPanels T NB I J K alpha A ao ab ar ac B bo bb br bc packTeam team)[(⟨b.val * (I * J) + (i.val * J + j.val),
        Gemm.Lemmas.batch_pos_lt b.isLt i.isLt j.isLt⟩ : Fin (NB * (I * J)))]
      = alpha * Update.fmaSum (fun k => A.view.read (ao + (b.val : Int) * ab + (i.val : Int) * ar + (k : Int) * ac))
          (fun k => B.view.read (bo + (b.val : Int) * bb + (k : Int) * br + (j.val : Int) * bc)) K :=
  Ops.Internal.getElem_tiledPanels T NB I J K hI hJ alpha A ao ab ar ac B bo bb br bc packTeam team b i j

/-- **The tiles of `tiledAuto` give the entries of the products**, packed or not, `B` in place or not: for tiles
that fit the matrices, the entry `(i, j)` of the product `b` is `alpha` times the fused fold over `k` of `A` at
`ao + b ab + i ar + k ac` and `B` at `bo + b bb + k br + j bc`, in either regime and for every value of the
machine-dependent fields of `L` (`cap`, `l3`). -/
theorem getElem_tiledAuto (L : GemmCodes R) (T : Tile R) (NB I J K : Nat) (hI : T.tm ≤ I) (hJ : T.tn ≤ J)
    (alpha : R) (A : AnyBuf R .real) (ao ab ar ac : Int) (B : AnyBuf R .real) (bo bb br bc : Int) (b : Fin NB)
    (i : Fin I) (j : Fin J) :
    (tiledAuto L T NB I J K alpha A ao ab ar ac B bo bb br bc)[(⟨b.val * (I * J) + (i.val * J + j.val),
        Gemm.Lemmas.batch_pos_lt b.isLt i.isLt j.isLt⟩ : Fin (NB * (I * J)))]
      = alpha * Update.fmaSum (fun k => A.view.read (ao + (b.val : Int) * ab + (i.val : Int) * ar + (k : Int) * ac))
          (fun k => B.view.read (bo + (b.val : Int) * bb + (k : Int) * br + (j.val : Int) * bc)) K :=
  Ops.Internal.getElem_tiledAuto L T NB I J K hI hJ alpha A ao ab ar ac B bo bb br bc b i j

/-- The compiled `entries` is `Gemm.entries`. -/
theorem entries_eq (c : Code gemmEntryA.toKernel R) (I J K : Nat) (alpha : R) (A B : AnyBuf R .real) :
    entries c I J K alpha A B = Gemm.entries I J K alpha A B :=
  Ops.Internal.entries_eq c I J K alpha A B

/-- **Inside the shape, the row-major buffer of an operand is read as its gathered tensor**: a plain layout
selects the entry `e` at the position `e`. -/
theorem read_rowMajorBuf (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (e : Nat)
    (he : e < shape.numel) :
    (rowMajorBuf L xs xmap).view.read (e : Int) = (AnyBuf.ofTensor (Layout.gather xs xmap)).view.read (e : Int) :=
  Ops.Internal.read_rowMajorBuf L xs xmap e he

omit [KernelOps R] in
/-- `matSource` of a row-major operand from position `0`: the tensor and its row-major numbers. -/
theorem matSource_plain (L : LibCodes R) {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py}
    {n : Nat} (xs : R^[n]) (l : Layout (.prod gb (.prod gx gy)) h(n)) (keep : Nat × Nat × Nat → Bool)
    (h : Layout.plain l = true) :
    matSource L xs l keep = (AnyBuf.ofTensor xs, 0, ((gx.numel * gy.numel : Nat) : Int), (gy.numel : Int), 1) :=
  Ops.Internal.matSource_plain L xs l keep h

/-- **The operand as the tiles read it is the operand**: inside the shape, the buffer of `matSource` read at
`o + b sb + x sx + y sy` is the row-major buffer of the operand read at its row-major position `b (X Y) + x Y + y`
(`X`, `Y` the entries of the groups of the rows and the columns). -/
theorem read_matSource (L : LibCodes R) {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py} {n : Nat}
    (xs : R^[n]) (l : Layout (.prod gb (.prod gx gy)) h(n)) (keep : Nat × Nat × Nat → Bool) (b x y : Nat)
    (hb : b < gb.numel) (hx : x < gx.numel) (hy : y < gy.numel) :
    (matSource L xs l keep).1.view.read ((matSource L xs l keep).2.1 + (b : Int) * (matSource L xs l keep).2.2.1
        + (x : Int) * (matSource L xs l keep).2.2.2.1 + (y : Int) * (matSource L xs l keep).2.2.2.2)
      = (rowMajorBuf L xs l).view.read (((b * (gx.numel * gy.numel) + x * gy.numel + y : Nat) : Int)) :=
  Ops.Internal.read_matSource L xs l keep b x y hb hx hy

end Ops.Lemmas

/-! ### The product -/

variable [KernelOps R] {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

omit [KernelOps R] in
/-- The tiles that are picked fit the matrix. -/
theorem GemmCodes.Lemmas.pick_fits (L : GemmCodes R) (I J : Nat) (T : Tile R) (h : L.pick I J = some T) :
    T.tm ≤ I ∧ T.tn ≤ J :=
  Internal.pick_fits L I J T h

/-- **A matrix whose entries are `alpha` times the fused folds of the row-major buffers of the operands is, as
the flat row-major tensor, the batched product without a batch**, in every model. -/
theorem Lemmas.reindex_eq_gemmNew (L : LibCodes R) (hb : bs.numel = 1) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (P : Tensor R (Fin is.numel × Fin js.numel))
    (hP : ∀ (i : Fin is.numel) (j : Fin js.numel), P[(i, j)]
      = alpha * Update.fmaSum
          (fun k => (Ops.rowMajorBuf L A amap).view.read (((i.val * ks.numel + k : Nat) : Int)))
          (fun k => (Ops.rowMajorBuf L B bmap).view.read (((k * js.numel + j.val : Nat) : Int)))
          ks.numel) :
    P.reindex (J := Fin (bs.prod (is.prod js)).numel) (Lemmas.numel_of_batch_one hb)
      = KernelLang.Ops.gemmNew alpha A amap B bmap :=
  Internal.reindex_eq_gemmNew L hb alpha A amap B bmap P hP

/-- **A matrix given flat whose entries are `alpha` times the fused folds of the row-major buffers of the operands
is the batched product without a batch**, in every model. -/
theorem Lemmas.flat_eq_gemmNew (L : LibCodes R) (hb : bs.numel = 1) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (P : Tensor R (Fin (is.numel * js.numel)))
    (hP : ∀ (i : Fin is.numel) (j : Fin js.numel),
      P[(⟨i.val * js.numel + j.val, Nat.mul_add_lt_mul_of_lt_of_lt_right i.isLt j.isLt⟩ : Fin (is.numel * js.numel))]
        = alpha * Update.fmaSum
            (fun k => (Ops.rowMajorBuf L A amap).view.read (((i.val * ks.numel + k : Nat) : Int)))
            (fun k => (Ops.rowMajorBuf L B bmap).view.read (((k * js.numel + j.val : Nat) : Int)))
            ks.numel) :
    P.reindex (J := Fin (bs.prod (is.prod js)).numel) (Lemmas.numel_of_batch_one hb)
      = KernelLang.Ops.gemmNew alpha A amap B bmap := by
  -- the same tensor over pairs of indices
  let Q : Tensor R (Fin is.numel × Fin js.numel) := Tensor.ofFn fun p =>
    P[(⟨p.1.val * js.numel + p.2.val, Nat.mul_add_lt_mul_of_lt_of_lt_right p.1.isLt p.2.isLt⟩ :
      Fin (is.numel * js.numel))]
  have hQ : P.reindex (J := Fin (bs.prod (is.prod js)).numel) (Lemmas.numel_of_batch_one hb)
      = Q.reindex (J := Fin (bs.prod (is.prod js)).numel) (Lemmas.numel_of_batch_one hb) := by
    refine Tensor.Lemmas.ext fun g => ?_
    rw [Tensor.Lemmas.getElem_reindex, Tensor.Lemmas.getElem_reindex, Tensor.Lemmas.getElem_ofFn]
    congr 1
    refine Fin.ext ?_
    have h1 := IndexType.val_toFin_pair
      (IndexType.fromFin (Fin.cast (Lemmas.numel_of_batch_one hb).symm (IndexType.toFin g)) : Fin is.numel × Fin js.numel).1
      (IndexType.fromFin (Fin.cast (Lemmas.numel_of_batch_one hb).symm (IndexType.toFin g)) : Fin is.numel × Fin js.numel).2
    simp only [Prod.mk.eta, IndexType.toFin_fromFin] at h1
    exact h1
  rw [hQ]
  refine Lemmas.reindex_eq_gemmNew L hb alpha A amap B bmap Q fun i j => ?_
  rw [Tensor.Lemmas.getElem_ofFn]
  exact hP i j

/-- **The entry-by-entry product with a batch on the host is `Ops.gemmNew`**: the launch of `gemmBatch` on the
row-major buffers of the operands, in every model. -/
theorem Lemmas.gemmBatch_runHost_eq (L : GemmCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmBatch.runHost L.lib.gemmBatch (↑is.numel, ↑js.numel, ↑ks.numel, alpha, ())
        (Ops.rowMajorBuf L.lib A amap, Ops.rowMajorBuf L.lib B bmap, ())
        (Fin (bs.prod (is.prod js)).numel)
      = KernelLang.Ops.gemmNew alpha A amap B bmap :=
  Internal.gemmBatch_runHost_eq L alpha A amap B bmap

/-- **A batch of products given flat whose entry `(i, j)` of the product `b` is `alpha` times the fused fold of
the row-major buffers of the operands is `Ops.gemmNew`**, in every model: the entry at `b (I J) + i J + j` is the
entry of `Ops.gemmNew` there. -/
theorem Lemmas.batch_eq_gemmNew (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (P : R^[(bs.prod (is.prod js)).numel])
    (hP : ∀ (b : Fin bs.numel) (i : Fin is.numel) (j : Fin js.numel),
      P[(⟨b.val * (is.numel * js.numel) + (i.val * js.numel + j.val),
          Gemm.Lemmas.batch_pos_lt b.isLt i.isLt j.isLt⟩ : Fin (bs.numel * (is.numel * js.numel)))]
        = alpha * Update.fmaSum
            (fun k => (Ops.rowMajorBuf L A amap).view.read
              (((b.val * (is.numel * ks.numel) + i.val * ks.numel + k : Nat) : Int)))
            (fun k => (Ops.rowMajorBuf L B bmap).view.read
              (((b.val * (ks.numel * js.numel) + k * js.numel + j.val : Nat) : Int)))
            ks.numel) :
    P = KernelLang.Ops.gemmNew alpha A amap B bmap :=
  Internal.batch_eq_gemmNew L alpha A amap B bmap P hP

/-- **The product by tiles on the host is `Ops.gemmNew`**: the same tensor for every shape, layout and batch,
whatever the codes and the tiles, through any instance of `KernelOps R`. -/
theorem Lemmas.gemmNewByTiles_eq (L : GemmCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNewByTiles L alpha A amap B bmap = KernelLang.Ops.gemmNew alpha A amap B bmap :=
  Internal.gemmNewByTiles_eq L alpha A amap B bmap

/-- **Into a plain destination of the size of the product, without `beta`, the result is the product itself**, in
every model: nothing needs to be put anywhere. -/
theorem Lemmas.scatter_plain {q : Rank} {shape : Shape q} {cn : Nat} (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (h : Layout.plain cmap = true) (hn : shape.numel = cn) :
    KernelLang.Ops.scatterOpt none P C cmap hc = P.reindex (J := Fin cn) hn := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [KernelLang.Ops.Lemmas.getElem_scatterOpt_dest none P C cmap hc ⟨j.val, hn ▸ j.isLt⟩ j
    (Layout.Lemmas.pos_plain cmap h _), Tensor.Lemmas.getElem_reindex]
  rfl

/-- **The product into a destination layout by tiles on the host is `Ops.gemm`**: the same tensor for every
shape, layout, batch and `beta`, through any instance of `KernelOps R`. Over `ℝ` it is NumLean's `tensorGemm`
(`Ops.Lemmas.gemm_eq_tensorGemm`). -/
theorem Lemmas.gemmByTiles_eq (L : GemmCodes R) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    gemmByTiles L alpha beta A amap B bmap C cmap hc = KernelLang.Ops.gemm alpha beta A amap B bmap C cmap hc := by
  unfold gemmByTiles KernelLang.Ops.gemm
  rw [← Lemmas.gemmNewByTiles_eq L]
  cases beta with
  | some β => exact Ops.Lemmas.scatterOpt_eq L.lib (some β) _ C cmap hc
  | none =>
    simp only
    split
    · rename_i h
      exact (Lemmas.scatter_plain _ C cmap hc h.1 h.2).symm
    · exact Ops.Lemmas.scatterOpt_eq L.lib none _ C cmap hc

end Host

end NumLean.KernelLang
