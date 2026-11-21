module

public import NumLean.Kernel.Host.GemmFast
public import NumLean.Kernel.Host.Internal.GemmFast
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Lib.GemmTileLemmas
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.ScatterLemmas
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# The fast matrix product on the host: it is `Ops.gemmNewR`

The theorems about `Host/GemmFast.lean`. The one to use:

* **`Host.Lemmas.gemmNewTile_eq`**: for any codes `L` and through any instance of `KernelOps R`,
  `Host.gemmNewTile L alpha A amap B bmap = Ops.gemmNewR alpha A amap B bmap`: the same tensor, for every shape,
  layout and batch, whatever tiles ran. So the theorems about `Ops.gemmNewR` hold for it: its entries in every
  model (`Ops.Lemmas.getElem_gemmNewR`: `alpha` times the fused fold `Update.fmaSum` over `k`), over `ℝ` it is
  NumLean's `tensorGemmNew` (`Ops.Lemmas.gemmNewR_eq_tensorGemmNew`), and the rounding bounds of `Ring/`, which
  are stated for that fold.

* **`Host.Lemmas.gemmTileR_eq`**: `Host.gemmTileR L alpha beta A amap B bmap C cmap hc
  = Ops.gemmR alpha beta A amap B bmap C cmap hc zero`, for every `zero` (with `Host.Lemmas.scatter_plain`: into a
  plain destination of the size of the product, without `beta`, the result is the product). Over `ℝ` this is
  NumLean's `tensorGemm` (`Ops.Lemmas.gemmR_eq_tensorGemm`), and `Ring.gemmR_error_le` bounds its rounding.

What it stands on:

* `Layout.Lemmas.pos_plain`: a plain layout sends the index at the row-major position `e` to the entry `e`
  (with `dot_rowStrides`, `pos_rowMajorStrides`, `rowGo_spec`, `rowMajorStrides_of_rowGo`);
* `Host.Compiled.Lemmas.runAt64_eq`, `Host.Code.Lemmas.run64_eq_run`: a launch by the C with 64-bit integers is
  the launch;
* `Host.Ops.Lemmas.tiledC_eq`, `entries_eq`: the compiled launches are `Gemm.tiledC`, `Gemm.entries`;
* `Host.Ops.Lemmas.read_rowMajorBuf`: inside the shape, the row-major buffer of an operand is read as its
  gathered tensor;
* `Host.Lemmas.gemmBatch_runHost_eq`: the launch of `gemmBatch` (a product with a batch) is `Ops.gemmNewR`;
* `Host.Lemmas.flat_eq_gemmNewR`, `Host.Lemmas.reindex_eq_gemmNewR`: a matrix whose entries are `alpha` times
  the fused folds of the gathered operands (given flat, or over pairs of indices) is `Ops.gemmNewR` without a
  batch;
* `Host.TileCodes.Lemmas.pick_fits`: the tiles that are picked fit the matrix.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### Plain layouts -/

namespace Layout.Lemmas

/-- With the row-major strides, the position of indices is their row-major position. -/
theorem dot_rowStrides : ∀ (es ds : List Nat), Axes.dot ds (Layout.rowStrides es) = (Axes.flat es ds : Int)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: es, d :: ds => by
    simp only [Layout.rowStrides, Axes.dot, Axes.flat, dot_rowStrides es ds]
    push_cast
    rfl

variable {q : Rank} {shape : Shape q}

/-- **The position of the index at the row-major position `i` in a layout with the row-major strides is
`offset + i`.** -/
theorem pos_rowMajorStrides {m : Nat} (l : Layout shape h(m)) (h : Layout.rowMajorStrides l = true) (i : Nat)
    (hi : i < shape.numel) :
    (((l.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int)
      = Layout.offZ l + (i : Int) := by
  have hi' : i < shape.toList.prod := by rw [← Axes.Lemmas.numel_eq_prod]; exact hi
  have hs : Layout.strsZ l = Layout.rowStrides shape.toList := by simpa [Layout.rowMajorStrides] using h
  rw [← Axes.Lemmas.layout_pos_fromFin, hs, Axes.Lemmas.digits_eq_dig _ _ hi', dot_rowStrides,
    Axes.Lemmas.flat_dig _ _ hi']

/-- The strides before axes of one entry are the row-major strides. -/
theorem rowStridesAcc_one : ∀ es : List Nat, Layout.rowStridesAcc es 1 = Layout.rowStrides es
  | [] => rfl
  | _ :: es => by simp [Layout.rowStridesAcc, Layout.rowStrides, rowStridesAcc_one es]

/-- The strides of two groups of axes. -/
theorem rowStridesAcc_append : ∀ (xs ys : List Nat) (acc : Nat),
    Layout.rowStridesAcc (xs ++ ys) acc
      = Layout.rowStridesAcc xs (ys.prod * acc) ++ Layout.rowStridesAcc ys acc
  | [], _, _ => rfl
  | _ :: xs, ys, acc => by
    simp only [List.cons_append, Layout.rowStridesAcc, rowStridesAcc_append xs ys acc, List.prod_append,
      Nat.mul_assoc]

/-- When the walk does not fail, the strides are the row-major ones. -/
theorem rowGo_spec : {p : HTuple.Profile} → (sh : HTuple Nat p) → (st : HTuple (HTuple Nat .leaf) p) → (c : Nat) →
    Layout.rowGo sh st c ≠ 0 →
      c ≠ 0 ∧ (st.toList.map fun s => ((s.toScalar : Nat) : Int)) = Layout.rowStridesAcc sh.toList (c - 1) ∧
        Layout.rowGo sh st c - 1 = sh.toList.prod * (c - 1)
  | .unit, .unit, .unit, c, h => ⟨h, rfl, by simp [Layout.rowGo, HTuple.toList]⟩
  | .leaf, .leaf e, .leaf s, c, h => by
    by_cases hc : c ≠ 0 ∧ s.toScalar = c - 1
    · have hv : Layout.rowGo (.leaf e) (.leaf s) c = (c - 1) * e + 1 := by
        simp only [Layout.rowGo]
        split
        · rfl
        · contradiction
      rw [hv]
      exact ⟨hc.1, by simp [HTuple.toList, Layout.rowStridesAcc, hc.2], by simp [HTuple.toList, Nat.mul_comm]⟩
    · have hz : Layout.rowGo (.leaf e) (.leaf s) c = 0 := by
        simp only [Layout.rowGo]
        split
        · contradiction
        · rfl
      exact absurd hz h
  | .prod _ _, .prod a b, .prod sa sb, c, h => by
    simp only [Layout.rowGo] at h ⊢
    obtain ⟨h1, h2, h3⟩ := rowGo_spec a sa _ h
    obtain ⟨g1, g2, g3⟩ := rowGo_spec b sb c h1
    refine ⟨g1, ?_, ?_⟩
    · simp only [HTuple.toList, List.map_append, rowStridesAcc_append, h2, g2, g3]
    · simp only [HTuple.toList, List.prod_append, h3, g3, Nat.mul_assoc]

/-- A layout that passes the walk has the row-major strides. -/
theorem rowMajorStrides_of_rowGo {m : Nat} (l : Layout shape h(m)) (h : Layout.rowGo shape l.stride 2 ≠ 0) :
    Layout.rowMajorStrides l = true := by
  obtain ⟨_, h2, _⟩ := rowGo_spec shape l.stride 2 h
  simp only [Layout.rowMajorStrides, beq_iff_eq, Layout.strsZ]
  rw [h2]
  exact rowStridesAcc_one _

/-- **A plain layout sends the index at the row-major position `e` to the entry `e`.** -/
theorem pos_plain {n : Nat} (l : Layout shape h(n)) (h : Layout.plain l = true) (e : Fin shape.numel) :
    (l.eval (IndexType.fromFin (I := FinHTuple shape) e).val).toScalar = e.val := by
  simp only [Layout.plain, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  have := pos_rowMajorStrides l (rowMajorStrides_of_rowGo l h.1) e.val e.isLt
  have h0 : Layout.offZ l = 0 := by simp [Layout.offZ, h.2]
  rw [h0, Int.zero_add] at this
  exact_mod_cast this

end Layout.Lemmas

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-! ### Launches with the C that has 64-bit integers -/

/-- **The output number `o` of a launch by the C with 64-bit integers is the reference.** -/
theorem Host.Compiled.Lemmas.runAt64_eq (c : Host.Compiled R) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m)) :
    c.runAt64 params ins gdims o init = c.k.evalTensorAt params ins gdims o init := by
  unfold Host.Compiled.runAt64
  split
  · exact Host.Lemmas.semantics_eq _
  · rfl

/-- **The launch of the compiled code of `k` by the C with 64-bit integers is the launch of `k`**, through any
instance of `KernelOps`. -/
theorem Host.Code.Lemmas.run64_eq_run [KernelOps R] {k : Kernel} (c : Host.Code k R) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    c.run64 params ins gdims init h = k.run params ins gdims init h := by
  obtain ⟨c, rfl⟩ := c
  exact (Host.Compiled.Lemmas.runAt64_eq c params ins gdims 0 init).trans
    (KernelOps.run_eq c.k params ins gdims init h).symm

namespace Host

/-! ### The compiled launches are the launches of `Lib/GemmTile.lean` -/

namespace Ops.Lemmas

variable [KernelOps R] {q : Rank} {shape : Shape q}

/-- The compiled `tiledC` is `Gemm.tiledC`. -/
theorem tiledC_eq (T : Tile R) (I J K : Nat) (alpha : R) (A B : AnyBuf R .real) :
    tiledC T I J K alpha A B = Gemm.tiledC T.tm T.tn I J K alpha A B :=
  Code.Lemmas.run64_eq_run _ _ _ _ _ _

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

end Ops.Lemmas

/-! ### The product -/

variable [KernelOps R] {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

omit [ROps R] [KernelOps R] in
/-- The tiles that are picked fit the matrix. -/
theorem TileCodes.Lemmas.pick_fits (L : TileCodes R) (I J : Nat) (T : Tile R) (h : L.pick I J = some T) :
    T.tm ≤ I ∧ T.tn ≤ J := by
  have fits : ∀ T : Tile R, T.fits I J = true → T.tm ≤ I ∧ T.tn ≤ J := fun T hT => by
    simpa [Tile.fits] using hT
  unfold TileCodes.pick at h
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
theorem Lemmas.reindex_eq_gemmNewR (L : LibCodes R) (hb : bs.numel = 1) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (P : Tensor R (Fin is.numel × Fin js.numel))
    (hP : ∀ (i : Fin is.numel) (j : Fin js.numel), P[(i, j)]
      = alpha * Update.fmaSum
          (fun k => (Ops.rowMajorBuf L A amap).view.read (((i.val * ks.numel + k : Nat) : Int)))
          (fun k => (Ops.rowMajorBuf L B bmap).view.read (((k * js.numel + j.val : Nat) : Int)))
          ks.numel) :
    P.reindex (J := Fin (bs.prod (is.prod js)).numel) (numel_of_batch_one hb)
      = KernelLang.Ops.gemmNewR alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  rw [Tensor.Lemmas.getElem_reindex, KernelLang.Ops.Lemmas.getElem_gemmNewR]
  generalize hp : (IndexType.fromFin (Fin.cast (numel_of_batch_one hb).symm (IndexType.toFin g)) :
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
theorem Lemmas.flat_eq_gemmNewR (L : LibCodes R) (hb : bs.numel = 1) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (P : Tensor R (Fin (is.numel * js.numel)))
    (hP : ∀ (i : Fin is.numel) (j : Fin js.numel),
      P[(⟨i.val * js.numel + j.val, Nat.mul_add_lt_mul_of_lt_of_lt_right i.isLt j.isLt⟩ : Fin (is.numel * js.numel))]
        = alpha * Update.fmaSum
            (fun k => (Ops.rowMajorBuf L A amap).view.read (((i.val * ks.numel + k : Nat) : Int)))
            (fun k => (Ops.rowMajorBuf L B bmap).view.read (((k * js.numel + j.val : Nat) : Int)))
            ks.numel) :
    P.reindex (J := Fin (bs.prod (is.prod js)).numel) (numel_of_batch_one hb)
      = KernelLang.Ops.gemmNewR alpha A amap B bmap := by
  -- the same tensor over pairs of indices
  let Q : Tensor R (Fin is.numel × Fin js.numel) := Tensor.ofFn fun p =>
    P[(⟨p.1.val * js.numel + p.2.val, Nat.mul_add_lt_mul_of_lt_of_lt_right p.1.isLt p.2.isLt⟩ :
      Fin (is.numel * js.numel))]
  have hQ : P.reindex (J := Fin (bs.prod (is.prod js)).numel) (numel_of_batch_one hb)
      = Q.reindex (J := Fin (bs.prod (is.prod js)).numel) (numel_of_batch_one hb) := by
    refine Tensor.Lemmas.ext fun g => ?_
    rw [Tensor.Lemmas.getElem_reindex, Tensor.Lemmas.getElem_reindex, Tensor.Lemmas.getElem_ofFn]
    congr 1
    refine Fin.ext ?_
    have h1 := IndexType.val_toFin_pair
      (IndexType.fromFin (Fin.cast (numel_of_batch_one hb).symm (IndexType.toFin g)) : Fin is.numel × Fin js.numel).1
      (IndexType.fromFin (Fin.cast (numel_of_batch_one hb).symm (IndexType.toFin g)) : Fin is.numel × Fin js.numel).2
    simp only [Prod.mk.eta, IndexType.toFin_fromFin] at h1
    exact h1
  rw [hQ]
  refine Lemmas.reindex_eq_gemmNewR L hb alpha A amap B bmap Q fun i j => ?_
  rw [Tensor.Lemmas.getElem_ofFn]
  exact hP i j

/-- **The entry-by-entry product with a batch on the host is `Ops.gemmNewR`**: the launch of `gemmBatch` on the
row-major buffers of the operands, in every model. -/
theorem Lemmas.gemmBatch_runHost_eq (L : TileCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmBatch.runHost L.lib.gemmBatch (↑is.numel, ↑js.numel, ↑ks.numel, alpha, ())
        (Ops.rowMajorBuf L.lib A amap, Ops.rowMajorBuf L.lib B bmap, ())
        (Fin (bs.prod (is.prod js)).numel)
      = KernelLang.Ops.gemmNewR alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  rw [KernelLang.Ops.Lemmas.getElem_gemmNewR]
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

/-- **The product by tiles on the host is `Ops.gemmNewR`**: the same tensor for every shape, layout and batch,
whatever the codes and the tiles, through any instance of `KernelOps R`. -/
theorem Lemmas.gemmNewTile_eq (L : TileCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNewTile L alpha A amap B bmap = KernelLang.Ops.gemmNewR alpha A amap B bmap := by
  unfold gemmNewTile
  split
  · rename_i hb
    split
    · rename_i T hT
      obtain ⟨hI, hJ⟩ := TileCodes.Lemmas.pick_fits L _ _ T hT
      refine Lemmas.flat_eq_gemmNewR L.lib hb alpha A amap B bmap _ fun i j => ?_
      rw [Ops.Lemmas.tiledC_eq]
      exact Gemm.Lemmas.getElem_tiledC T.tm T.tn _ _ _ T.tm_pos T.tn_pos hI hJ alpha _ _ i j
    · refine Lemmas.reindex_eq_gemmNewR L.lib hb alpha A amap B bmap _ fun i j => ?_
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

/-- **The product into a destination layout by tiles on the host is `Ops.gemmR`** (whatever the tensor `zero`
that `Ops.gemmR` computes into): the same tensor for every shape, layout, batch and `beta`, through any instance
of `KernelOps R`. Over `ℝ` it is NumLean's `tensorGemm` (`Ops.Lemmas.gemmR_eq_tensorGemm`). -/
theorem Lemmas.gemmTileR_eq (L : TileCodes R) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective)
    (zero : R^[(bs.prod (is.prod js)).numel]) :
    gemmTileR L alpha beta A amap B bmap C cmap hc = KernelLang.Ops.gemmR alpha beta A amap B bmap C cmap hc zero := by
  unfold gemmTileR KernelLang.Ops.gemmR
  rw [KernelLang.Ops.Lemmas.gemmNew_eq, ← Lemmas.gemmNewTile_eq L]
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
