/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.Gemm
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Host.Internal.GemmFast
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

What it stands on:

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
      = Gemm.tiledC T.tm T.tn NB I J K alpha ao ab ar ac bo bb bg br bq A B := by
  unfold tiledC
  split
  · exact (Code.Lemmas.runNew_eq_run _ _ _ _ _ _ _ Host.Compiled.zeroT).trans (Code.Lemmas.run_eq_run _ _ _ _ _ _)
  · exact Code.Lemmas.run_eq_run _ _ _ _ _ _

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
  (Code.Lemmas.runNew_eq_run _ _ _ _ _ _ _ Host.Compiled.zeroT).trans (Code.Lemmas.run_eq_run _ _ _ _ _ _)

/-- The compiled `tiledCP` is `Gemm.tiledCP`. -/
theorem tiledCP_eq (T : Tile R) (mb I J K : Nat) (alpha : R) (A : AnyBuf R .real) (bo br bc : Int)
    (B : AnyBuf R .real) (packTeam team : Nat) :
    tiledCP T mb I J K alpha A bo br bc B packTeam team = Gemm.tiledCP T.tm T.tn mb I J K alpha A bo br bc B := by
  -- the launch on equal panels is the same launch (the proof of independence follows the panels)
  have key : ∀ (x y : Tensor R (Fin (1 * ((J + T.tn - 1) / T.tn * K * T.tn)))) (_ : x = y) (Z : Tensor R (Fin (I * J)))
      (h1 : (gemmTileCP T.tm T.tn).Independent ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
        (A.view, ((AnyBuf.ofTensor x).view, ())) [(Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).1, (J + T.tn - 1) / T.tn, (Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).2] (I * J))
      (h2 : (gemmTileCP T.tm T.tn).Independent ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
        (A.view, ((AnyBuf.ofTensor y).view, ())) [(Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).1, (J + T.tn - 1) / T.tn, (Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).2] (I * J)),
      (gemmTileCP T.tm T.tn).run ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (AnyBuf.ofTensor x, ()))
          [(Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).1, (J + T.tn - 1) / T.tn, (Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).2] Z h1
        = (gemmTileCP T.tm T.tn).run ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (AnyBuf.ofTensor y, ()))
          [(Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).1, (J + T.tn - 1) / T.tn, (Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).2] Z h2 := by
    intro x y hxy Z h1 h2
    subst hxy
    rfl
  unfold tiledCP
  split
  · exact (Code.Lemmas.runNew_eq_run _ _ _ _ _ _ _ Host.Compiled.zeroT).trans
      ((Code.Lemmas.run_eq_run T.pcode _ _ _ _ _).trans (key _ _ (packB_eq T 1 J K bo 0 br bc B packTeam) _ _ _))
  · exact (Code.Lemmas.run_eq_run T.pcode _ _ _ _ _).trans (key _ _ (packB_eq T 1 J K bo 0 br bc B packTeam) _ _ _)

/-- **The entries of the tiles of a batch on the panels of `B`**: for tiles that fit the matrices, the entry
`(i, j)` of the product `b` is `alpha` times the fused fold over `k` of `A` at `ao + b ab + i ar + k ac` and `B` at
`bo + b bb + k br + j bc`. -/
theorem getElem_tiledPanels (T : Tile R) (NB I J K : Nat) (hI : T.tm ≤ I) (hJ : T.tn ≤ J) (alpha : R)
    (A : AnyBuf R .real) (ao ab ar ac : Int) (B : AnyBuf R .real) (bo bb br bc : Int) (packTeam team : Nat)
    (b : Fin NB) (i : Fin I) (j : Fin J) :
    (tiledPanels T NB I J K alpha A ao ab ar ac B bo bb br bc packTeam team)[(⟨b.val * (I * J) + (i.val * J + j.val),
        Gemm.Lemmas.batch_pos_lt b.isLt i.isLt j.isLt⟩ : Fin (NB * (I * J)))]
      = alpha * Update.fmaSum (fun k => A.view.read (ao + (b.val : Int) * ab + (i.val : Int) * ar + (k : Int) * ac))
          (fun k => B.view.read (bo + (b.val : Int) * bb + (k : Int) * br + (j.val : Int) * bc)) K := by
  unfold tiledPanels
  rw [tiledC_eq, Gemm.Lemmas.getElem_tiledC T.tm T.tn NB I J K T.tm_pos T.tn_pos hI hJ, packB_eq]
  congr 1
  refine KernelLang.Ops.Lemmas.fmaSum_congr _ fun k hk => ⟨rfl, ?_⟩
  exact Gemm.Lemmas.read_packB T.tn NB J K T.tn_pos hJ bo bb br bc B b.val k j.val b.isLt hk j.isLt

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
          (fun k => B.view.read (bo + (b.val : Int) * bb + (k : Int) * br + (j.val : Int) * bc)) K := by
  unfold tiledAuto
  split
  · split
    · rename_i _ hb
      obtain ⟨h1, h2, h3, h4⟩ := hb
      have hb0 : b.val = 0 := by have := b.isLt; omega
      rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_nat_reindex]
      simp only [hb0, Nat.zero_mul, Nat.zero_add]
      rw [← Tensor.Lemmas.getElem_fin_eq_getElem_nat (k := (⟨i.val * J + j.val,
        Nat.mul_add_lt_mul_of_lt_of_lt_right i.isLt j.isLt⟩ : Fin (I * J))), tiledCP_eq,
        Gemm.Lemmas.getElem_tiledCP T.tm T.tn _ _ _ _ T.tm_pos T.tn_pos hI hJ alpha _ _ _ _ _ i j]
      congr 1
      refine KernelLang.Ops.Lemmas.fmaSum_congr _ fun k _ => ⟨?_, ?_⟩
      · rw [h2, h3, h4]
        push_cast
        ring_nf
      · congr 1
        push_cast
        ring
    · exact getElem_tiledPanels T NB I J K hI hJ alpha A ao ab ar ac B bo bb br bc _ _ b i j
  · rename_i hn
    have hc : bc = 1 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hn
      exact hn.2
    rw [tiledC_eq, Gemm.Lemmas.getElem_tiledC T.tm T.tn NB I J K T.tm_pos T.tn_pos hI hJ]
    congr 1
    refine KernelLang.Ops.Lemmas.fmaSum_congr _ fun k _ => ⟨rfl, ?_⟩
    rw [Gemm.Lemmas.readB_inPlace, hc, Int.mul_one]

/-- The compiled `entries` is `Gemm.entries`. -/
theorem entries_eq (c : Code gemmEntryA.toKernel R) (I J K : Nat) (alpha : R) (A B : AnyBuf R .real) :
    entries c I J K alpha A B = Gemm.entries I J K alpha A B :=
  ElemKernel.Lemmas.runHost_eq _ _ _ _ _

/-- **Inside the shape, the row-major buffer of an operand is read as its gathered tensor**: a plain layout
selects the entry `e` at the position `e`. -/
theorem read_rowMajorBuf (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (e : Nat)
    (he : e < shape.numel) :
    (rowMajorBuf L xs xmap).view.read (e : Int) = (AnyBuf.ofTensor (Layout.gather xs xmap)).view.read (e : Int) := by
  unfold rowMajorBuf
  split
  · rename_i h
    have hlt : e < n := by
      have := FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).isLt
      rw [Layout.Lemmas.pos_plain xmap h ⟨e, he⟩] at this
      exact this
    rw [AnyBuf.Lemmas.read_ofTensor _ ⟨e, he⟩, AnyBuf.Lemmas.read_ofTensor _ ⟨e, hlt⟩,
      Layout.Lemmas.getElem_gather, Tensor.Lemmas.getElem_fin_eq_getElem_nat]
    symm
    apply Tensor.Lemmas.getElem_nat_congr
    exact Layout.Lemmas.pos_plain xmap h ⟨e, he⟩
  · rw [Ops.Lemmas.gather_eq]

omit [KernelOps R] in
/-- `matSource` of a row-major operand from position `0`: the tensor and its row-major numbers. -/
theorem matSource_plain (L : LibCodes R) {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py}
    {n : Nat} (xs : R^[n]) (l : Layout (.prod gb (.prod gx gy)) h(n)) (keep : Nat × Nat × Nat → Bool)
    (h : Layout.plain l = true) :
    matSource L xs l keep = (AnyBuf.ofTensor xs, 0, ((gx.numel * gy.numel : Nat) : Int), (gy.numel : Int), 1) := by
  unfold matSource
  rw [ite_eq_left h]

/-- **The operand as the tiles read it is the operand**: inside the shape, the buffer of `matSource` read at
`o + b sb + x sx + y sy` is the row-major buffer of the operand read at its row-major position `b (X Y) + x Y + y`
(`X`, `Y` the entries of the groups of the rows and the columns). -/
theorem read_matSource (L : LibCodes R) {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py} {n : Nat}
    (xs : R^[n]) (l : Layout (.prod gb (.prod gx gy)) h(n)) (keep : Nat × Nat × Nat → Bool) (b x y : Nat)
    (hb : b < gb.numel) (hx : x < gx.numel) (hy : y < gy.numel) :
    (matSource L xs l keep).1.view.read ((matSource L xs l keep).2.1 + (b : Int) * (matSource L xs l keep).2.2.1
        + (x : Int) * (matSource L xs l keep).2.2.2.1 + (y : Int) * (matSource L xs l keep).2.2.2.2)
      = (rowMajorBuf L xs l).view.read (((b * (gx.numel * gy.numel) + x * gy.numel + y : Nat) : Int)) := by
  have he : b * (gx.numel * gy.numel) + x * gy.numel + y < (gb.prod (gx.prod gy)).numel := by
    show _ < gb.numel * (gx.numel * gy.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hb (Nat.mul_add_lt_mul_of_lt_of_lt_right hx hy)
  unfold matSource
  by_cases hp : Layout.plain l = true
  · simp only [hp, ite_true]
    unfold rowMajorBuf
    rw [ite_eq_left hp]
    congr 1
    push_cast
    ring
  · simp only [hp, ite_false, Bool.false_eq_true]
    split
    · rename_i sb sx sy hm
      replace hm := (Option.filter_eq_some_iff.mp hm).1
      rw [read_rowMajorBuf L xs l _ he]
      -- the index of the row-major position `b (X Y) + x Y + y`
      let tb : FinHTuple gb := IndexType.fromFin (⟨b, hb⟩ : Fin gb.numel)
      let tx : FinHTuple gx := IndexType.fromFin (⟨x, hx⟩ : Fin gx.numel)
      let ty : FinHTuple gy := IndexType.fromFin (⟨y, hy⟩ : Fin gy.numel)
      let t : FinHTuple (gb.prod (gx.prod gy)) := tb.prod (tx.prod ty)
      have ht : ((IndexType.toFin t).val : Nat) = b * (gx.numel * gy.numel) + x * gy.numel + y := by
        rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod]
        simp only [tb, tx, ty, IndexType.toFin_fromFin]
        show y + gy.numel * x + (gx.numel * gy.numel) * b = _
        ring
      rw [← ht, Layout.Lemmas.read_gather xs l t]
      have hpos : (((l.eval t.val).toScalar : Nat) : Int)
          = Layout.offZ l + ((tb.val.rowMajorIndex gb * sb : Nat) : Int) + ((tx.val.rowMajorIndex gx * sx : Nat) : Int)
            + ((ty.val.rowMajorIndex gy * sy : Nat) : Int) :=
        Layout.Lemmas.pos_matStrides l sb sx sy hm tb.val tx.val ty.val
      simp only [tb, tx, ty, FinHTuple.Lemmas.rowMajorIndex_fromFin] at hpos
      have hlt := FinHTupleMap.Lemmas.eval_toScalar_lt l _ t.isLt
      have hq : Layout.offZ l + (b : Int) * (sb : Int) + (x : Int) * (sx : Int) + (y : Int) * (sy : Int)
          = (((l.eval t.val).toScalar : Nat) : Int) := by
        rw [hpos]
        push_cast
        ring
      dsimp only
      rw [hq]
      exact AnyBuf.Lemmas.read_ofTensor xs ⟨_, hlt⟩
    · unfold rowMajorBuf
      rw [ite_eq_right (by simpa using hp)]
      congr 1
      push_cast
      ring

end Ops.Lemmas

/-! ### The product -/

variable [KernelOps R] {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

omit [KernelOps R] in
/-- The tiles that are picked fit the matrix. -/
theorem GemmCodes.Lemmas.pick_fits (L : GemmCodes R) (I J : Nat) (T : Tile R) (h : L.pick I J = some T) :
    T.tm ≤ I ∧ T.tn ≤ J := by
  have fits : ∀ T : Tile R, T.fits I J = true → T.tm ≤ I ∧ T.tn ≤ J := fun T hT => by
    simpa [Tile.fits] using hT
  unfold GemmCodes.pick at h
  split at h
  · rename_i h1
    cases h
    exact fits _ (Bool.and_eq_true_iff.mp h1).2
  · split at h
    · rename_i h1
      cases h
      exact fits _ (Bool.and_eq_true_iff.mp h1).2
    · split at h
      · rename_i h1
        cases h
        exact fits _ h1
      · cases h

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
      = KernelLang.Ops.gemmNew alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  rw [Tensor.Lemmas.getElem_reindex, KernelLang.Ops.Internal.getElem_gemmNew]
  generalize hp : (IndexType.fromFin (Fin.cast (Lemmas.numel_of_batch_one hb).symm (IndexType.toFin g)) :
    Fin is.numel × Fin js.numel) = p
  obtain ⟨i, j⟩ := p
  have hv : i.val * js.numel + j.val = g.val := Internal.val_pair_of_fromFin _ i j hp
  rw [hP]
  obtain ⟨d1, d2, d3⟩ := Internal.div_mod_of_pair hv i.isLt j.isLt
  rw [d1, d2, d3, Nat.mod_eq_of_lt i.isLt]
  congr 1
  refine KernelLang.Ops.Lemmas.fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
  · have e : i.val * ks.numel + k = 0 * (is.numel * ks.numel) + i.val * ks.numel + k := by omega
    rw [← e]
    refine Ops.Lemmas.read_rowMajorBuf L A amap _ ?_
    show _ < bs.numel * (is.numel * ks.numel)
    rw [hb, Nat.one_mul]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right i.isLt hk
  · have e : k * js.numel + j.val = 0 * (ks.numel * js.numel) + k * js.numel + j.val := by omega
    rw [← e]
    refine Ops.Lemmas.read_rowMajorBuf L B bmap _ ?_
    show _ < bs.numel * (ks.numel * js.numel)
    rw [hb, Nat.one_mul]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hk j.isLt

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
      = KernelLang.Ops.gemmNew alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  rw [KernelLang.Ops.Internal.getElem_gemmNew]
  refine (congrArg (fun t : R^[(bs.prod (is.prod js)).numel] => t[g])
    (ElemKernel.Lemmas.runHost_eq gemmBatch L.lib.gemmBatch _ _ (Fin (bs.prod (is.prod js)).numel))).trans ?_
  refine (ElemKernel.Lemmas.getElem_run gemmBatch _ _ (Fin (bs.prod (is.prod js)).numel) g).trans ?_
  refine (gemmBatch.Lemmas.evalAt_eq is.numel js.numel ks.numel alpha _ _ g.val _).trans ?_
  congr 1
  have hg : g.val < bs.numel * (is.numel * js.numel) := g.isLt
  have hIJ : 0 < is.numel * js.numel := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hg; omega
  have hJ : 0 < js.numel := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hIJ; omega
  have hI : 0 < is.numel := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hIJ; omega
  have hbq : g.val / (is.numel * js.numel) < bs.numel := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  have hi : g.val / js.numel % is.numel < is.numel := Nat.mod_lt _ hI
  have hj : g.val % js.numel < js.numel := Nat.mod_lt _ hJ
  refine KernelLang.Ops.Lemmas.fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
  · refine Ops.Lemmas.read_rowMajorBuf L.lib A amap _ ?_
    show _ < bs.numel * (is.numel * ks.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hbq (Nat.mul_add_lt_mul_of_lt_of_lt_right hi hk)
  · refine Ops.Lemmas.read_rowMajorBuf L.lib B bmap _ ?_
    show _ < bs.numel * (ks.numel * js.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hbq (Nat.mul_add_lt_mul_of_lt_of_lt_right hk hj)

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
    P = KernelLang.Ops.gemmNew alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  rw [KernelLang.Ops.Internal.getElem_gemmNew]
  have hg : g.val < bs.numel * (is.numel * js.numel) := g.isLt
  have hIJ : 0 < is.numel * js.numel := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hg; omega
  have hJ : 0 < js.numel := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hIJ; omega
  have hI : 0 < is.numel := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hIJ; omega
  have hbq : g.val / (is.numel * js.numel) < bs.numel := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  have hi : g.val / js.numel % is.numel < is.numel := Nat.mod_lt _ hI
  have hj : g.val % js.numel < js.numel := Nat.mod_lt _ hJ
  -- the position `g` is the entry `(g / J mod I, g mod J)` of the product `g / (I J)`
  have hmod : g.val % (is.numel * js.numel) = g.val / js.numel % is.numel * js.numel + g.val % js.numel := by
    have h1 := Nat.mod_mul_right_div_self g.val js.numel is.numel
    have h2 := Nat.mod_mul_right_mod g.val js.numel is.numel
    have h3 := Nat.div_add_mod (g.val % (js.numel * is.numel)) js.numel
    rw [h1, h2] at h3
    rw [Nat.mul_comm is.numel js.numel, ← h3, Nat.mul_comm]
  have hdec : g = (⟨g.val / (is.numel * js.numel) * (is.numel * js.numel)
      + (g.val / js.numel % is.numel * js.numel + g.val % js.numel), Gemm.Lemmas.batch_pos_lt hbq hi hj⟩ :
        Fin (bs.prod (is.prod js)).numel) := by
    refine Fin.ext ?_
    show g.val = g.val / (is.numel * js.numel) * (is.numel * js.numel)
      + (g.val / js.numel % is.numel * js.numel + g.val % js.numel)
    rw [← hmod, Nat.div_add_mod']
  have e := hP ⟨_, hbq⟩ ⟨_, hi⟩ ⟨_, hj⟩
  refine (congrArg (fun q => P[q]) hdec).trans (e.trans ?_)
  congr 1
  refine KernelLang.Ops.Lemmas.fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
  · refine Ops.Lemmas.read_rowMajorBuf L A amap _ ?_
    show _ < bs.numel * (is.numel * ks.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hbq (Nat.mul_add_lt_mul_of_lt_of_lt_right hi hk)
  · refine Ops.Lemmas.read_rowMajorBuf L B bmap _ ?_
    show _ < bs.numel * (ks.numel * js.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hbq (Nat.mul_add_lt_mul_of_lt_of_lt_right hk hj)

/-- **The product by tiles on the host is `Ops.gemmNew`**: the same tensor for every shape, layout and batch,
whatever the codes and the tiles, through any instance of `KernelOps R`. -/
theorem Lemmas.gemmNewByTiles_eq (L : GemmCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNewByTiles L alpha A amap B bmap = KernelLang.Ops.gemmNew alpha A amap B bmap := by
  unfold gemmNewByTiles
  split
  · rename_i T hT
    obtain ⟨hI, hJ⟩ := GemmCodes.Lemmas.pick_fits L _ _ T hT
    let ka : Nat × Nat × Nat → Bool := fun s => s.2.2 == 1 || decide (is.numel * ks.numel * L.bytes < L.copyAFrom)
    let kb : Nat × Nat × Nat → Bool := fun _ => true
    cases hp : (Layout.plain amap && Layout.plain bmap)
    swap
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true] at hp
      refine Lemmas.batch_eq_gemmNew L.lib alpha A amap B bmap _ fun b i j => ?_
      refine (Ops.Lemmas.getElem_tiledAuto L T _ _ _ _ hI hJ alpha _ _ _ _ _ _ _ _ _ _ b i j).trans ?_
      congr 1
      refine KernelLang.Ops.Lemmas.fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
      · have h := Ops.Lemmas.read_matSource L.lib A amap ka b.val i.val k b.isLt i.isLt hk
        rw [Ops.Lemmas.matSource_plain L.lib A amap ka hp.1] at h
        exact h
      · have h := Ops.Lemmas.read_matSource L.lib B bmap kb b.val k j.val b.isLt hk j.isLt
        rw [Ops.Lemmas.matSource_plain L.lib B bmap kb hp.2] at h
        exact h
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Lemmas.batch_eq_gemmNew L.lib alpha A amap B bmap _ fun b i j => ?_
    refine (Ops.Lemmas.getElem_tiledAuto L T _ _ _ _ hI hJ alpha (Ops.matSource L.lib A amap ka).1
      (Ops.matSource L.lib A amap ka).2.1 (Ops.matSource L.lib A amap ka).2.2.1
      (Ops.matSource L.lib A amap ka).2.2.2.1 (Ops.matSource L.lib A amap ka).2.2.2.2
      (Ops.matSource L.lib B bmap kb).1 (Ops.matSource L.lib B bmap kb).2.1 (Ops.matSource L.lib B bmap kb).2.2.1
      (Ops.matSource L.lib B bmap kb).2.2.2.1 (Ops.matSource L.lib B bmap kb).2.2.2.2 b i j).trans ?_
    congr 1
    refine KernelLang.Ops.Lemmas.fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
    · exact Ops.Lemmas.read_matSource L.lib A amap ka b.val i.val k b.isLt i.isLt hk
    · exact Ops.Lemmas.read_matSource L.lib B bmap kb b.val k j.val b.isLt hk j.isLt
  · split
    · rename_i hb
      refine Lemmas.reindex_eq_gemmNew L.lib hb alpha A amap B bmap _ fun i j => ?_
      rw [Ops.Lemmas.entries_eq]
      exact Gemm.Lemmas.getElem_entries _ _ _ alpha _ _ i j
    · exact Lemmas.gemmBatch_runHost_eq L alpha A amap B bmap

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
