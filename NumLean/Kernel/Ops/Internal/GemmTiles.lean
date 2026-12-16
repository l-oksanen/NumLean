/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm.EntryLemmas
public import NumLean.Kernel.Lib.Gemm.PackedLemmas
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.GemmTiles
public import NumLean.Kernel.Ops.UpdateLemmas
public import NumLean.Kernel.Run.LaunchLemmas
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# The matrix product by tiles: the proofs

The proofs of the theorems of `Ops/GemmTilesLemmas.lean`, in the namespace `Ops.Internal`: the launches of tiles that fit are
those of `Lib/Gemm/Entry.lean` and `Lib/Gemm/Packed.lean`; the entries of `tiledAuto` by either way; the operand as the tiles read
it; the product by tiles is `Ops.gemmNew`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### The launches -/

/-- **A launch of a constant `k` that is the kernel `k'`, which stores every entry of a fresh output, is the launch of `k'`** from any
initial contents. Stated for variables, so that no kernel is unfolded where it is used. -/
theorem runNewCovered_cast {k k' : Kernel} (hk : k = k') (params : Env R k'.sig.params) (ins : Ins R k'.sig.bufs)
    (gdims : List Nat) (m : Nat) (init : R^[m]) (h : k'.Independent params (Ins.views k'.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k'.outStores params (Ins.views k'.sig.bufs ins) gdims 0) :
    k.runNewCovered (hk ▸ params) (hk ▸ ins) gdims m (by subst hk; exact h) (by subst hk; exact hc)
      = k'.run params ins gdims init h := by
  subst hk
  exact (Kernel.Lemmas.runNewCovered_eq_runNew _ _ _ _ _ _ _).trans
    (Kernel.Lemmas.run_eq_runNew_of_covers _ _ _ _ init _ hc).symm

/-- `tiledC` is `Gemm.tiledC`. -/
theorem tiledC_eq (T : GemmTile) (NB I J K : Nat) (hf : T.tm ≤ I ∧ T.tn ≤ J) (alpha : R)
    (ao ab ar ac bo bb bg br bq : Int) (A B : AnyBuf R .real) :
    tiledC T NB I J K hf alpha ao ab ar ac bo bb bg br bq A B
      = Gemm.tiledC T.tm T.tn NB I J K alpha ao ab ar ac bo bb bg br bq A B := by
  refine runNewCovered_cast T.code_eq _ _ _ _ _ _ ?_
  exact (Gemm.Lemmas.tileC_covers T.tm T.tn I J K NB T.tm_pos T.tn_pos hf.1 hf.2 alpha ao ab ar ac bo bb bg br bq A.view B.view)

/-- `packB` is `Gemm.packB`. -/
theorem packB_eq (T : GemmTile) (NB J K : Nat) (bo bb br bc : Int) (B : AnyBuf R .real) :
    packB T NB J K bo bb br bc B = Gemm.packB T.tn NB J K bo bb br bc B := by
  refine runNewCovered_cast T.pack_eq _ _ _ _ _ _ ?_
  exact (Gemm.Lemmas.packB_covers T.tn J K NB T.tn_pos bo bb br bc B.view)

/-- `tiledCP` is `Gemm.tiledCP`. -/
theorem tiledCP_eq (T : GemmTile) (mb I J K : Nat) (hf : T.tm ≤ I ∧ T.tn ≤ J) (alpha : R) (A : AnyBuf R .real)
    (bo br bc : Int) (B : AnyBuf R .real) :
    tiledCP T mb I J K hf alpha A bo br bc B = Gemm.tiledCP T.tm T.tn mb I J K alpha A bo br bc B := by
  unfold tiledCP
  rw [packB_eq]
  refine runNewCovered_cast T.pcode_eq _ _ _ _ _ _ ?_
  exact (Gemm.Lemmas.tileCP_covers T.tm T.tn I J K _ _ T.tm_pos T.tn_pos hf.1 hf.2
      (Gemm.Lemmas.rowBlocks_cover _ mb (Lemmas.rowTiles_pos T.tm_pos hf.1)).1
      (Gemm.Lemmas.rowBlocks_cover _ mb (Lemmas.rowTiles_pos T.tm_pos hf.1)).2 alpha A.view _)

/-- **The entries of the tiles of a batch on the panels of `B`**: for tiles that fit the matrices, the entry
`(i, j)` of the product `b` is `alpha` times the fused fold over `k` of `A` at `ao + b ab + i ar + k ac` and `B` at
`bo + b bb + k br + j bc`. -/
theorem getElem_tiledPanels (T : GemmTile) (NB I J K : Nat) (hf : T.tm ≤ I ∧ T.tn ≤ J) (alpha : R)
    (A : AnyBuf R .real) (ao ab ar ac : Int) (B : AnyBuf R .real) (bo bb br bc : Int)
    (b : Fin NB) (i : Fin I) (j : Fin J) :
    (tiledPanels T NB I J K hf alpha A ao ab ar ac B bo bb br bc)[(⟨b.val * (I * J) + (i.val * J + j.val),
        Gemm.Lemmas.batch_pos_lt b.isLt i.isLt j.isLt⟩ : Fin (NB * (I * J)))]
      = alpha * Update.fmaSum (fun k => A.view.read (ao + (b.val : Int) * ab + (i.val : Int) * ar + (k : Int) * ac))
          (fun k => B.view.read (bo + (b.val : Int) * bb + (k : Int) * br + (j.val : Int) * bc)) K := by
  unfold tiledPanels
  rw [tiledC_eq, Gemm.Lemmas.getElem_tiledC T.tm T.tn NB I J K T.tm_pos T.tn_pos hf.1 hf.2, packB_eq]
  congr 1
  refine fmaSum_congr _ fun k hk => ⟨rfl, ?_⟩
  exact Gemm.Lemmas.read_packB T.tn NB J K T.tn_pos hf.2 bo bb br bc B b.val k j.val b.isLt hk j.isLt

/-- **The tiles of `tiledAuto` give the entries of the products**, packed or not, `B` in place or not: for tiles
that fit the matrices, the entry `(i, j)` of the product `b` is `alpha` times the fused fold over `k` of `A` at
`ao + b ab + i ar + k ac` and `B` at `bo + b bb + k br + j bc`, for every tuning and machine. -/
theorem getElem_tiledAuto (t : GemmTune) (m : GemmMachine) (T : GemmTile) (NB I J K : Nat) (hf : T.tm ≤ I ∧ T.tn ≤ J)
    (alpha : R) (A : AnyBuf R .real) (ao ab ar ac : Int) (B : AnyBuf R .real) (bo bb br bc : Int) (b : Fin NB)
    (i : Fin I) (j : Fin J) :
    (tiledAuto t m T NB I J K hf alpha A ao ab ar ac B bo bb br bc)[(⟨b.val * (I * J) + (i.val * J + j.val),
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
        Gemm.Lemmas.getElem_tiledCP T.tm T.tn _ _ _ _ T.tm_pos T.tn_pos hf.1 hf.2 alpha _ _ _ _ _ i j]
      congr 1
      refine fmaSum_congr _ fun k _ => ⟨?_, ?_⟩
      · rw [h2, h3, h4]
        push_cast
        ring_nf
      · congr 1
        push_cast
        ring
    · exact getElem_tiledPanels T NB I J K hf alpha A ao ab ar ac B bo bb br bc b i j
  · rename_i hn
    have hc : bc = 1 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hn
      exact hn.2
    rw [tiledC_eq, Gemm.Lemmas.getElem_tiledC T.tm T.tn NB I J K T.tm_pos T.tn_pos hf.1 hf.2]
    congr 1
    refine fmaSum_congr _ fun k _ => ⟨rfl, ?_⟩
    rw [Gemm.Lemmas.readB_inPlace, hc, Int.mul_one]

/-! ### The operands -/

/-- `matSource` of a row-major operand from position `0`: the tensor and its row-major numbers. -/
theorem matSource_plain {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py}
    {n : Nat} (xs : R^[n]) (l : Layout (.prod gb (.prod gx gy)) h(n)) (keep : Nat × Nat × Nat → Bool)
    (h : Layout.plain l = true) :
    matSource xs l keep = (AnyBuf.ofTensor xs, 0, ((gx.numel * gy.numel : Nat) : Int), (gy.numel : Int), 1) := by
  unfold matSource
  rw [ite_eq_left h]

/-- **The operand as the tiles read it is the operand**: inside the shape, the buffer of `matSource` read at
`o + b sb + x sx + y sy` is the row-major buffer of the operand read at its row-major position `b (X Y) + x Y + y`
(`X`, `Y` the entries of the groups of the rows and the columns). -/
theorem read_matSource {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py} {n : Nat}
    (xs : R^[n]) (l : Layout (.prod gb (.prod gx gy)) h(n)) (keep : Nat × Nat × Nat → Bool) (b x y : Nat)
    (hb : b < gb.numel) (hx : x < gx.numel) (hy : y < gy.numel) :
    (matSource xs l keep).1.view.read ((matSource xs l keep).2.1 + (b : Int) * (matSource xs l keep).2.2.1
        + (x : Int) * (matSource xs l keep).2.2.2.1 + (y : Int) * (matSource xs l keep).2.2.2.2)
      = (operandD xs l).view.read (((b * (gx.numel * gy.numel) + x * gy.numel + y : Nat) : Int)) := by
  have he : b * (gx.numel * gy.numel) + x * gy.numel + y < (gb.prod (gx.prod gy)).numel := by
    show _ < gb.numel * (gx.numel * gy.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hb (Nat.mul_add_lt_mul_of_lt_of_lt_right hx hy)
  unfold matSource
  by_cases hp : Layout.plain l = true
  · simp only [hp, ite_true]
    unfold operandD
    rw [ite_eq_left hp]
    congr 1
    push_cast
    ring
  · simp only [hp, ite_false, Bool.false_eq_true]
    split
    · rename_i sb sx sy hm
      replace hm := (Option.filter_eq_some_iff.mp hm).1
      rw [read_operandD xs l _ he]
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
    · unfold operandD
      rw [ite_eq_right (by simpa using hp)]
      congr 1
      push_cast
      ring

/-! ### The product -/

/-- The pair that `IndexType.fromFin` gives for the position `q` is at the row-major position `q`. -/
theorem val_pair_of_fromFin {I J : Nat} (q : Fin (I * J)) (i : Fin I) (j : Fin J)
    (hp : (IndexType.fromFin q : Fin I × Fin J) = (i, j)) : i.val * J + j.val = q.val := by
  have h1 := congrArg (fun p : Fin I × Fin J => (IndexType.toFin p).val) hp
  simp only [IndexType.toFin_fromFin] at h1
  rw [IndexType.val_toFin_pair] at h1
  exact h1.symm

/-- The quotients and the remainder of the row-major position `i * J + j` of a pair of indices. -/
theorem div_mod_of_pair {I J g i j : Nat} (hv : i * J + j = g) (hi : i < I) (hj : j < J) :
    g / (I * J) = 0 ∧ g / J = i ∧ g % J = j := by
  have hg : g < I * J := by
    rw [← hv]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right hi hj
  have hJ0 : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  refine ⟨Nat.div_eq_of_lt hg, ?_, ?_⟩
  · rw [← hv, Nat.mul_comm, Nat.mul_add_div hJ0, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [← hv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **A matrix whose entries are `alpha` times the fused folds of the row-major buffers of the operands is, as
the flat row-major tensor, the batched product without a batch**, in every model. -/
theorem reindex_eq_gemmNew (hb : bs.numel = 1) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (P : Tensor R (Fin is.numel × Fin js.numel))
    (hP : ∀ (i : Fin is.numel) (j : Fin js.numel), P[(i, j)]
      = alpha * Update.fmaSum
          (fun k => (operandD A amap).view.read (((i.val * ks.numel + k : Nat) : Int)))
          (fun k => (operandD B bmap).view.read (((k * js.numel + j.val : Nat) : Int)))
          ks.numel) :
    P.reindex (J := Fin (bs.prod (is.prod js)).numel) (Lemmas.numel_of_batch_one hb)
      = gemmNew alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  rw [Tensor.Lemmas.getElem_reindex, getElem_gemmNew]
  generalize hp : (IndexType.fromFin (Fin.cast (Lemmas.numel_of_batch_one hb).symm (IndexType.toFin g)) :
    Fin is.numel × Fin js.numel) = p
  obtain ⟨i, j⟩ := p
  have hv : i.val * js.numel + j.val = g.val := val_pair_of_fromFin _ i j hp
  rw [hP]
  obtain ⟨d1, d2, d3⟩ := div_mod_of_pair hv i.isLt j.isLt
  rw [d1, d2, d3, Nat.mod_eq_of_lt i.isLt]
  congr 1
  refine fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
  · have e : i.val * ks.numel + k = 0 * (is.numel * ks.numel) + i.val * ks.numel + k := by omega
    rw [← e]
    refine read_operandD A amap _ ?_
    show _ < bs.numel * (is.numel * ks.numel)
    rw [hb, Nat.one_mul]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right i.isLt hk
  · have e : k * js.numel + j.val = 0 * (ks.numel * js.numel) + k * js.numel + j.val := by omega
    rw [← e]
    refine read_operandD B bmap _ ?_
    show _ < bs.numel * (ks.numel * js.numel)
    rw [hb, Nat.one_mul]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hk j.isLt

/-- **The entry-by-entry product with a batch is `Ops.gemmNew`**: the launch of `gemmBatch` on the
row-major buffers of the operands, in every model. -/
theorem gemmBatch_eq {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmBatch.run (K := gemmBatch.built) (↑is.numel, ↑js.numel, ↑ks.numel, alpha, ())
        (operandD A amap, operandD B bmap, ())
        (Fin (bs.prod (is.prod js)).numel)
      = gemmNew alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  rw [getElem_gemmNew]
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
  refine fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
  · refine read_operandD A amap _ ?_
    show _ < bs.numel * (is.numel * ks.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hbq (Nat.mul_add_lt_mul_of_lt_of_lt_right hi hk)
  · refine read_operandD B bmap _ ?_
    show _ < bs.numel * (ks.numel * js.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hbq (Nat.mul_add_lt_mul_of_lt_of_lt_right hk hj)

/-- **A batch of products given flat whose entry `(i, j)` of the product `b` is `alpha` times the fused fold of
the row-major buffers of the operands is `Ops.gemmNew`**, in every model: the entry at `b (I J) + i J + j` is the
entry of `Ops.gemmNew` there. -/
theorem batch_eq_gemmNew {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (P : R^[(bs.prod (is.prod js)).numel])
    (hP : ∀ (b : Fin bs.numel) (i : Fin is.numel) (j : Fin js.numel),
      P[(⟨b.val * (is.numel * js.numel) + (i.val * js.numel + j.val),
          Gemm.Lemmas.batch_pos_lt b.isLt i.isLt j.isLt⟩ : Fin (bs.numel * (is.numel * js.numel)))]
        = alpha * Update.fmaSum
            (fun k => (operandD A amap).view.read
              (((b.val * (is.numel * ks.numel) + i.val * ks.numel + k : Nat) : Int)))
            (fun k => (operandD B bmap).view.read
              (((b.val * (ks.numel * js.numel) + k * js.numel + j.val : Nat) : Int)))
            ks.numel) :
    P = gemmNew alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  rw [getElem_gemmNew]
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
  refine fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
  · refine read_operandD A amap _ ?_
    show _ < bs.numel * (is.numel * ks.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hbq (Nat.mul_add_lt_mul_of_lt_of_lt_right hi hk)
  · refine read_operandD B bmap _ ?_
    show _ < bs.numel * (ks.numel * js.numel)
    rw [Nat.add_assoc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hbq (Nat.mul_add_lt_mul_of_lt_of_lt_right hk hj)

/-- **The product by tiles is `Ops.gemmNew`**: the same tensor for every shape, layout and batch,
whatever the codes and the tiles, through any instance of `KernelOps R`. -/
theorem gemmNewByTiles_eq (t : GemmTune) (m : GemmMachine) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNewByTiles t m alpha A amap B bmap = gemmNew alpha A amap B bmap := by
  unfold gemmNewByTiles
  split
  · rename_i T hT
    let ka : Nat × Nat × Nat → Bool := fun s => s.2.2 == 1 || decide (is.numel * ks.numel * t.bytes < t.copyAFrom)
    let kb : Nat × Nat × Nat → Bool := fun _ => true
    cases hp : (Layout.plain amap && Layout.plain bmap)
    swap
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true] at hp
      refine batch_eq_gemmNew alpha A amap B bmap _ fun b i j => ?_
      refine (getElem_tiledAuto t m T.1 _ _ _ _ T.2 alpha _ _ _ _ _ _ _ _ _ _ b i j).trans ?_
      congr 1
      refine fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
      · have h := read_matSource A amap ka b.val i.val k b.isLt i.isLt hk
        rw [matSource_plain A amap ka hp.1] at h
        exact h
      · have h := read_matSource B bmap kb b.val k j.val b.isLt hk j.isLt
        rw [matSource_plain B bmap kb hp.2] at h
        exact h
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine batch_eq_gemmNew alpha A amap B bmap _ fun b i j => ?_
    refine (getElem_tiledAuto t m T.1 _ _ _ _ T.2 alpha (matSource A amap ka).1
      (matSource A amap ka).2.1 (matSource A amap ka).2.2.1
      (matSource A amap ka).2.2.2.1 (matSource A amap ka).2.2.2.2
      (matSource B bmap kb).1 (matSource B bmap kb).2.1 (matSource B bmap kb).2.2.1
      (matSource B bmap kb).2.2.2.1 (matSource B bmap kb).2.2.2.2 b i j).trans ?_
    congr 1
    refine fmaSum_congr _ fun k hk => ⟨?_, ?_⟩
    · exact read_matSource A amap ka b.val i.val k b.isLt i.isLt hk
    · exact read_matSource B bmap kb b.val k j.val b.isLt hk j.isLt
  · split
    · rename_i hb
      refine reindex_eq_gemmNew hb alpha A amap B bmap _ fun i j => ?_
      exact Gemm.Lemmas.getElem_entries _ _ _ alpha _ _ i j
    · exact gemmBatch_eq alpha A amap B bmap

/-- **Into a plain destination of the size of the product, without `beta`, the result is the product itself**, in
every model: nothing needs to be put anywhere. -/
theorem scatter_plain {q : Rank} {shape : Shape q} {cn : Nat} (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (h : Layout.plain cmap = true) (hn : shape.numel = cn) :
    scatterOpt none P C cmap hc = P.reindex (J := Fin cn) hn := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Lemmas.getElem_scatterOpt_dest none P C cmap hc ⟨j.val, hn ▸ j.isLt⟩ j
    (Layout.Lemmas.pos_plain cmap h _), Tensor.Lemmas.getElem_reindex]
  rfl

/-- `putProduct` is `scatterOpt`. -/
theorem putProduct_eq {q : Rank} {shape : Shape q} {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : putProduct beta P C cmap hc = scatterOpt beta P C cmap hc := by
  cases beta with
  | some β => rfl
  | none =>
    unfold putProduct
    dsimp only
    split
    · rename_i h
      exact (scatter_plain P C cmap hc h.1 h.2).symm
    · rfl

/-- **The product into a destination layout by tiles is `Ops.gemm`**: the same tensor for every shape, layout, batch and
`beta`. -/
theorem gemmByTiles_eq (t : GemmTune) (m : GemmMachine) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    gemmByTiles t m alpha beta A amap B bmap C cmap hc = gemm alpha beta A amap B bmap C cmap hc := by
  unfold gemmByTiles gemm
  rw [putProduct_eq, gemmNewByTiles_eq]

end NumLean.KernelLang.Ops.Internal
