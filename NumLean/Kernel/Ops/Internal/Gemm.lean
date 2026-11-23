module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Lib.Gemm.Tiled
public import NumLean.Kernel.Lib.Gemm.EntryLemmas
public import NumLean.Kernel.Lib.GemmLemmas
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.ScatterLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Run.TensorLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# `tensorGemmNew` and `tensorGemm` through NumLean's layouts of any rank: the proofs

The reference forms and the proofs of the theorems of `Ops/GemmLemmas.lean`.

* `gemmNewRef alpha A amap B bmap`, `gemmRef …`: **the reference forms** of `gemmNew` and `gemm`: the two operands
  gathered through their layouts (`Layout.gather`), then one launch of `gemmBatch` that computes every entry by
  itself (and `scatterOpt` into the destination layout);
* `Internal.fmaSum_real`, `fmaSum_congr`, `entry_eq_fmaSum`: over `ℝ` the fused fold is the sum of the products,
  in every model it depends on its terms below the count only, and the entry `Gemm.entry` of the kernels of
  `Lib/Gemm/Tiled.lean` is one; `Internal.lt_grid`: the grid of `⌈n / b⌉` tiles of `b` covers `n`;
  `Internal.getElem_scalAll`: the entries of `scalAll`;
* `Internal.read_operandD`: an operand passed without a gather (its layout is plain, `Layout.Lemmas.pos_plain`)
  reads as its gathered tensor inside the shape; `Internal.getElem_gemmLaunchD`, `getElem_gemmPickD`, `getElem_gemmRunD`: the entry
  `b (I J) + i J + j` of the launch of a tile is `alpha` times the fold over `k` of the matrices of the batch
  element `b`;
* `Ops.Internal.getElem_gemmNewRef`: in every model the entry of `gemmNewRef` at the row-major position `g` is
  `alpha` times the fused fold over `k` (`Update.fmaSum`) of the products of the gathered entries;
  `gemmNewRef_eq_tensorGemmNew`, `gemmRef_eq_tensorGemm`: over `ℝ` they are NumLean's;
* `Ops.Internal.gemmNew_eq`, `gemm_eq`: **`gemmNew` and `gemm` are `gemmNewRef` and `gemmRef`** in every model, for
  any tile and either kind of loads (bit for bit on floats).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The batched product through layouts of any rank**, into a fresh row-major tensor, by the gathered operands
and one launch of `gemmBatch`: the reference form of `gemmNew`. -/
def gemmNewRef {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : R^[(bs.prod (is.prod js)).numel] :=
  gemmBatch.run (K := gemmBatch.built) ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
    (AnyBuf.ofTensor (Layout.gather A amap), (AnyBuf.ofTensor (Layout.gather B bmap), ()))
    (Fin (bs.prod (is.prod js)).numel)

/-- **The batched product into a destination layout**: the fresh product of `gemmNewRef`, then one launch that
puts it into `C` through `cmap` (`scatterOpt`): the reference form of `gemm`. -/
def gemmRef {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : R^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : R^[cn] :=
  scatterOpt beta (gemmNewRef alpha A amap B bmap) C cmap hc

end NumLean.KernelLang.Ops

/-! ## The fused fold, the launches, the operands -/

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

/-- Over `ℝ` the fused fold is the sum of the products. -/
theorem fmaSum_real (f g : Nat → ℝ) : ∀ n : Nat, Update.fmaSum f g n = ∑ k ∈ Finset.range n, f k * g k
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, ← fmaSum_real f g n]
    show f n * g n + _ = _
    ring

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The grid of `⌈n / b⌉` tiles of `b` covers `n`. -/
theorem lt_grid {n b i : Nat} (hb : 0 < b) (hi : i < n) : i < (n + b - 1) / b * b := by
  have h1 := Nat.div_add_mod (n + b - 1) b
  have h2 := Nat.mod_lt (n + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

/-- The entries of `scalAll`. -/
theorem getElem_scalAll {m : Nat} (a : R) (y : R^[m]) (j : Fin m) : (scalAll a y)[j] = a * y[j] := by
  unfold scalAll
  refine (StoreKernel.Lemmas.getElem_runInPlace scalS _ (AnyBuf.ofTensor y, ()) m .here _ _ j).trans ?_
  have hd := Update.Lemmas.scalS_destAt a 0 1 (AnyBuf.ofTensor y).view m j.val 0
  have hv := Update.Lemmas.scalS_valAt a 0 1 (AnyBuf.ofTensor y).view m j.val 0
  have hj : (0 : Int) + (j.val : Int) * 1 = (j.val : Int) := by simp
  have key := StoreKernel.Lemmas.evalSeq_dest scalS (a, (0, (1, ()))) ((AnyBuf.ofTensor y).view, ()) m m
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (initFn y) (i := j.val) (s := 0) j.isLt
    (by rw [Update.Lemmas.scalS_countAt]; omega)
    (by rw [hd, hj]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hj, hv, hj, AnyBuf.Lemmas.read_ofTensor] at key
  exact key

/-- The fold of the entry of a product is the fused sum of its terms. -/
theorem entry_eq_fmaSum (A B : BufView R .real) (J K i j : Nat) : ∀ n : Nat,
    Gemm.entry A B J K i j n
      = Update.fmaSum (fun k => A.read (((i * K + k : Nat) : Int))) (fun k => B.read (((k * J + j : Nat) : Int))) n
  | 0 => rfl
  | n + 1 => by
    show ROps.fma _ _ (Gemm.entry A B J K i j n) = ROps.fma _ _ _
    rw [entry_eq_fmaSum A B J K i j n]

omit [KernelOps R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The fused sum depends on its terms below the count only. -/
theorem fmaSum_congr {f g f' g' : Nat → R} : ∀ (n : Nat), (∀ k, k < n → f k = f' k ∧ g k = g' k) →
    Update.fmaSum f g n = Update.fmaSum f' g' n
  | 0, _ => rfl
  | n + 1, h => by
    show ROps.fma (f n) (g n) (Update.fmaSum f g n) = ROps.fma (f' n) (g' n) (Update.fmaSum f' g' n)
    rw [(h n (by omega)).1, (h n (by omega)).2, fmaSum_congr n fun k hk => h k (by omega)]

end

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **Inside the shape, an operand passed to the product is read as its gathered tensor**: a plain layout selects
the entry `e` at the position `e`. -/
theorem read_operandD {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (e : Nat)
    (he : e < shape.numel) :
    (operandD xs xmap).view.read (e : Int) = (AnyBuf.ofTensor (Layout.gather xs xmap)).view.read (e : Int) := by
  unfold operandD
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
  · rfl

/-! ### The launch -/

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
      = alpha * Gemm.entry (Gemm.drop bA.view (b * (I * K))) (Gemm.drop bB.view (b * (K * J))) J K i j K := by
  subst hk
  have hs := Gemm.Lemmas.regB_store_mem wy wx gm gn kv v al ex hv hkv I J K GY NB gxn hal hex alpha bA.view bB.view
    b i j hb hi hj hgi hgj
  by_cases hc : gemmCoversD wy wx gm gn v I J GY (NB * GY) gxn m
  · simp only [gemmLaunchD, hc, ↓reduceDIte]
    exact (congrArg (fun t : R^[m] => t[(⟨_, hd⟩ : Fin m)])
      (Kernel.Lemmas.runNewCovered_eq_runNew _ _ _ _ _ _ _)).trans
      (Kernel.Lemmas.getElem_runNew_of_store _ _ _ _ _ _ _ _ hd hs)
  · simp only [gemmLaunchD, hc, ↓reduceDIte]
    exact Kernel.Lemmas.getElem_runNew_of_store _ _ _ _ _ _ _ _ hd hs

/-- **The entry `b (I J) + i J + j` of the launch of a tile in either form** (`gemmPickD`): `alpha` times the fold
over `k` of the matrices of the batch element `b`. -/
theorem getElem_gemmPickD (kx k : Kernel) (wy wx gm gn kv v : Nat) (al : Bool)
    (hkx : kx = gemmRegB wy wx gm gn kv v false true) (hk : k = gemmRegB wy wx gm gn kv v al) (hv : 0 < v)
    (hkv : 0 < kv) (exact : Bool) (I J K GY NB gxn : Nat) (hal : al = true → K % v = 0 ∧ J % v = 0) (alpha : R)
    (bA bB : AnyBuf R .real) (m : Nat)
    (b i j : Nat) (hb : b < NB) (hi : i < I) (hj : j < J) (hgi : i < GY * (wy * (gm * v)))
    (hgj : j < gxn * (wx * (gn * v))) (hd : b * (I * J) + i * J + j < m) :
    (gemmPickD kx k wy wx gm gn kv v al hkx hk hv hkv exact I J K GY (NB * GY) gxn hal alpha bA bB m)[(⟨_, hd⟩ : Fin m)]
      = alpha * Gemm.entry (Gemm.drop bA.view (b * (I * K))) (Gemm.drop bB.view (b * (K * J))) J K i j K := by
  unfold gemmPickD
  split
  · exact getElem_gemmLaunchD _ _ _ _ _ _ _ _ _ hkx hv hkv I J K GY NB gxn _ _ alpha bA bB m b i j hb hi hj hgi hgj hd
  · exact getElem_gemmLaunchD _ _ _ _ _ _ _ _ _ hk hv hkv I J K GY NB gxn _ _ alpha bA bB m b i j hb hi hj hgi hgj hd

/-- **The entry `b (I J) + i J + j` of the launch of `gemmPipe`**: as `getElem_gemmLaunchD`. -/
theorem getElem_gemmLaunchPD (k : Kernel) (wy wx gm gn kv v : Nat) (hk : k = gemmPipe wy wx gm gn kv v)
    (hv : 0 < v) (hkv : 0 < kv) (hL : 0 < wy * wx) (I J K GY NB gxn : Nat)
    (hex : Gemm.ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R) (bA bB : AnyBuf R .real) (m : Nat)
    (b i j : Nat) (hb : b < NB) (hi : i < I) (hj : j < J) (hgi : i < GY * (wy * (gm * v)))
    (hgj : j < gxn * (wx * (gn * v))) (hd : b * (I * J) + i * J + j < m) :
    (gemmLaunchPD k wy wx gm gn kv v hk hv hkv hL I J K GY (NB * GY) gxn hex alpha bA bB m)[(⟨_, hd⟩ : Fin m)]
      = alpha * Gemm.entry (Gemm.drop bA.view (b * (I * K))) (Gemm.drop bB.view (b * (K * J))) J K i j K := by
  subst hk
  have hs := Gemm.Lemmas.pipe_store_mem wy wx gm gn kv v hv hkv hL I J K GY NB gxn hex alpha bA.view bB.view
    b i j hb hi hj hgi hgj
  by_cases hc : gemmCoversD wy wx gm gn v I J GY (NB * GY) gxn m
  · simp only [gemmLaunchPD, hc, ↓reduceDIte]
    exact (congrArg (fun t : R^[m] => t[(⟨_, hd⟩ : Fin m)])
      (Kernel.Lemmas.runNewCovered_eq_runNew _ _ _ _ _ _ _)).trans
      (Kernel.Lemmas.getElem_runNew_of_store _ _ _ _ _ _ _ _ hd hs)
  · simp only [gemmLaunchPD, hc, ↓reduceDIte]
    exact Kernel.Lemmas.getElem_runNew_of_store _ _ _ _ _ _ _ _ hd hs

/-- **The entry `b (I J) + i J + j` of the launch of a tile with the pipelined product** (`gemmPickPD`). -/
theorem getElem_gemmPickPD (kx k : Kernel) (wy wx gm gn kvx kv v : Nat) (al : Bool)
    (hkx : kx = gemmPipe wy wx gm gn kvx v) (hk : k = gemmRegB wy wx gm gn kv v al) (hv : 0 < v)
    (hkvx : 0 < kvx) (hkv : 0 < kv) (hL : 0 < wy * wx) (exact : Bool) (I J K GY NB gxn : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0) (alpha : R) (bA bB : AnyBuf R .real) (m : Nat)
    (b i j : Nat) (hb : b < NB) (hi : i < I) (hj : j < J) (hgi : i < GY * (wy * (gm * v)))
    (hgj : j < gxn * (wx * (gn * v))) (hd : b * (I * J) + i * J + j < m) :
    (gemmPickPD kx k wy wx gm gn kvx kv v al hkx hk hv hkvx hkv hL exact I J K GY (NB * GY) gxn hal alpha bA bB
        m)[(⟨_, hd⟩ : Fin m)]
      = alpha * Gemm.entry (Gemm.drop bA.view (b * (I * K))) (Gemm.drop bB.view (b * (K * J))) J K i j K := by
  unfold gemmPickPD
  split
  · exact getElem_gemmLaunchPD _ _ _ _ _ _ _ hkx hv hkvx hL I J K GY NB gxn _ alpha bA bB m b i j hb hi hj hgi hgj hd
  · exact getElem_gemmLaunchD _ _ _ _ _ _ _ _ _ hk hv hkv I J K GY NB gxn _ _ alpha bA bB m b i j hb hi hj hgi hgj hd

/-- **The entry `b (I J) + i J + j` of the product of `nb` matrices by any tile**: `alpha` times the fold over `k`
of the matrices of the batch element `b`. -/
theorem getElem_gemmRunD (t : GemmTileD) (al : Bool) (I J K nb : Nat) (hal : al = true → K % 4 = 0 ∧ J % 4 = 0)
    (alpha : R) (bA bB : AnyBuf R .real) (m : Nat) (exact : Bool) (b i j : Nat) (hb : b < nb) (hi : i < I)
    (hj : j < J) (hd : b * (I * J) + i * J + j < m) :
    (gemmRunD t al I J K nb hal alpha bA bB m exact)[(⟨_, hd⟩ : Fin m)]
      = alpha * Gemm.entry (Gemm.drop bA.view (b * (I * K))) (Gemm.drop bB.view (b * (K * J))) J K i j K := by
  cases t <;> cases al
  case t128.false =>
    exact getElem_gemmPickPD _ _ 16 16 2 2 2 4 4 _ rfl rfl (by decide) (by decide) (by decide) (by decide) exact
      I J K _ nb _ (fun h => absurd h Bool.false_ne_true)
      alpha bA bB m b i j hb hi hj (lt_grid (by decide) hi) (lt_grid (by decide) hj) hd
  case t128.true =>
    exact getElem_gemmPickPD _ _ 16 16 2 2 2 4 4 _ rfl rfl (by decide) (by decide) (by decide) (by decide) exact
      I J K _ nb _ (fun h => hal h) alpha bA bB m b i j hb hi hj (lt_grid (by decide) hi) (lt_grid (by decide) hj) hd
  case t64.false =>
    exact getElem_gemmPickPD _ _ 16 16 1 1 4 4 4 _ rfl rfl (by decide) (by decide) (by decide) (by decide) exact
      I J K _ nb _ (fun h => absurd h Bool.false_ne_true)
      alpha bA bB m b i j hb hi hj (lt_grid (by decide) hi) (lt_grid (by decide) hj) hd
  case t64.true =>
    exact getElem_gemmPickPD _ _ 16 16 1 1 4 4 4 _ rfl rfl (by decide) (by decide) (by decide) (by decide) exact
      I J K _ nb _ (fun h => hal h) alpha bA bB m b i j hb hi hj (lt_grid (by decide) hi) (lt_grid (by decide) hj) hd
  all_goals
    exact getElem_gemmPickD _ _ _ _ _ _ _ _ _ rfl rfl (by decide) (by decide) exact I J K _ nb _
      (by intro h; first | exact absurd h Bool.false_ne_true | (have := hal h; omega))
      alpha bA bB m b i j hb hi hj (lt_grid (by decide) hi) (lt_grid (by decide) hj) hd

end

end NumLean.KernelLang.Ops.Internal

/-! ## The products -/

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of `gemmNewRef`, in every model**: `alpha` times the fused fold over `k` of the products of the
gathered entries. -/
theorem getElem_gemmNewRef {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (g : Fin (bs.prod (is.prod js)).numel) :
    (gemmNewRef alpha A amap B bmap)[g]
      = alpha * Update.fmaSum
          (fun k => (AnyBuf.ofTensor (Layout.gather A amap)).view.read
            (((g.val / (is.numel * js.numel) * (is.numel * ks.numel) + g.val / js.numel % is.numel * ks.numel + k : Nat) : Int)))
          (fun k => (AnyBuf.ofTensor (Layout.gather B bmap)).view.read
            (((g.val / (is.numel * js.numel) * (ks.numel * js.numel) + k * js.numel + g.val % js.numel : Nat) : Int)))
          ks.numel := by
  unfold gemmNewRef
  refine (ElemKernel.Lemmas.getElem_run gemmBatch _ _ (Fin (bs.prod (is.prod js)).numel) g).trans ?_
  exact gemmBatch.Lemmas.evalAt_eq is.numel js.numel ks.numel alpha _ _ g.val _

end

/-- **Over `ℝ`, `gemmNewRef` is NumLean's `tensorGemmNew`**, for layouts over groups of axes of any rank. -/
theorem gemmNewRef_eq_tensorGemmNew {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {an bn : Nat} (alpha : ℝ) (A : ℝ^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNewRef alpha A amap B bmap = TensorRingOps.tensorGemmNew (Ks := Rs) false false alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  -- the index of the entry
  obtain ⟨t, rfl⟩ : ∃ t : FinHTuple (bs.prod (is.prod js)), g = IndexType.toFin t :=
    ⟨IndexType.fromFin g, (IndexType.toFin_fromFin g).symm⟩
  obtain ⟨⟨tb, tij⟩, ht⟩ : ∃ p : FinHTuple bs × FinHTuple (is.prod js), t = p.1.prod p.2 :=
    ⟨FinHTuple.prodEquiv _ _ t, ((FinHTuple.prodEquiv _ _).symm_apply_apply t).symm⟩
  obtain ⟨⟨ti, tj⟩, hij⟩ : ∃ p : FinHTuple is × FinHTuple js, tij = p.1.prod p.2 :=
    ⟨FinHTuple.prodEquiv _ _ tij, ((FinHTuple.prodEquiv _ _).symm_apply_apply tij).symm⟩
  subst hij; subst ht
  rw [TensorRingOps.getElem_tensorGemmNew, getElem_gemmNewRef]
  -- the row-major position of the entry, and its three indices from it
  have hi' := (IndexType.toFin ti).isLt
  have hj' := (IndexType.toFin tj).isLt
  have hg : (IndexType.toFin (tb.prod (ti.prod tj))).val
      = (IndexType.toFin tj).val + js.numel * ((IndexType.toFin ti).val + is.numel * (IndexType.toFin tb).val) := by
    rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod]
    show _ + is.numel * js.numel * _ = _
    ring
  have hJ : 0 < js.numel := by omega
  have hI : 0 < is.numel := by omega
  have d3 : (IndexType.toFin (tb.prod (ti.prod tj))).val % js.numel = (IndexType.toFin tj).val := by
    rw [hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']
  have dq : (IndexType.toFin (tb.prod (ti.prod tj))).val / js.numel
      = (IndexType.toFin ti).val + is.numel * (IndexType.toFin tb).val := by
    rw [hg, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hj', Nat.zero_add]
  have d2 : (IndexType.toFin (tb.prod (ti.prod tj))).val / js.numel % is.numel = (IndexType.toFin ti).val := by
    rw [dq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
  have d1 : (IndexType.toFin (tb.prod (ti.prod tj))).val / (is.numel * js.numel) = (IndexType.toFin tb).val := by
    rw [Nat.mul_comm is.numel, ← Nat.div_div_eq_div_mul, dq, Nat.add_mul_div_left _ _ hI, Nat.div_eq_of_lt hi',
      Nat.zero_add]
  rw [d1, d2, d3, fmaSum_real, Finset.sum_range (fun k =>
    (AnyBuf.ofTensor (Layout.gather A amap)).view.read
        ((((IndexType.toFin tb).val * (is.numel * ks.numel) + (IndexType.toFin ti).val * ks.numel + k : Nat) : Int)) *
      (AnyBuf.ofTensor (Layout.gather B bmap)).view.read
        ((((IndexType.toFin tb).val * (ks.numel * js.numel) + k * js.numel + (IndexType.toFin tj).val : Nat) : Int))),
    ← FinHTuple.Lemmas.sum_fromFin ks]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (IndexType.toFin (IndexType.fromFin (I := FinHTuple ks) k)).val = k.val := by
    rw [IndexType.toFin_fromFin]
  have pa : (IndexType.toFin tb).val * (is.numel * ks.numel) + (IndexType.toFin ti).val * ks.numel + k.val
      = (IndexType.toFin (tb.prod (ti.prod (IndexType.fromFin (I := FinHTuple ks) k)))).val := by
    rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod, hk]
    show _ = _ + is.numel * ks.numel * _
    ring
  have pb : (IndexType.toFin tb).val * (ks.numel * js.numel) + k.val * js.numel + (IndexType.toFin tj).val
      = (IndexType.toFin (tb.prod ((IndexType.fromFin (I := FinHTuple ks) k).prod tj))).val := by
    rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod, hk]
    show _ = _ + ks.numel * js.numel * _
    ring
  rw [pa, pb, Layout.Lemmas.read_gather, Layout.Lemmas.read_gather]
  simp [starIf]

/-! ### Into a destination layout: `tensorGemm` -/

open Classical in
/-- **Over `ℝ`, `gemmRef` is NumLean's `tensorGemm`**: for layouts over groups of axes of any rank, any batch, and
`beta` given or not. -/
theorem gemmRef_eq_tensorGemm {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ]
    [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {an bn cn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : ℝ^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    gemmRef alpha beta A amap B bmap C cmap hc
      = TensorRingOps.tensorGemm (Ks := Rs) false false alpha beta A amap B bmap C cmap hc := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold gemmRef
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    getElem_scatterOpt, TensorRingOps.getElem_tensorGemm, gemmNewRef_eq_tensorGemmNew (Rs := Rs)]
  split
  · rename_i hi
    generalize cmap.rangeNatInv j.val hi = t
    obtain ⟨⟨tb, tij⟩, rfl⟩ : ∃ p : FinHTuple bs × FinHTuple (is.prod js), t = p.1.prod p.2 :=
      ⟨FinHTuple.prodEquiv _ _ t, ((FinHTuple.prodEquiv _ _).symm_apply_apply t).symm⟩
    obtain ⟨⟨ti, tj⟩, rfl⟩ : ∃ p : FinHTuple is × FinHTuple js, tij = p.1.prod p.2 :=
      ⟨FinHTuple.prodEquiv _ _ tij, ((FinHTuple.prodEquiv _ _).symm_apply_apply tij).symm⟩
    rw [TensorRingOps.getElem_tensorGemmNew]
    have h1 : FinHTuple.prodEquiv bs (is.prod js) (tb.prod (ti.prod tj)) = (tb, ti.prod tj) :=
      (FinHTuple.prodEquiv bs (is.prod js)).apply_symm_apply (tb, ti.prod tj)
    have h2 : FinHTuple.prodEquiv is js (ti.prod tj) = (ti, tj) :=
      (FinHTuple.prodEquiv is js).apply_symm_apply (ti, tj)
    show _ = match FinHTuple.prodEquiv bs (is.prod js) (tb.prod (ti.prod tj)) with
      | (b, ij) => _
    rw [h1]
    show _ = match FinHTuple.prodEquiv is js (ti.prod tj) with
      | (i, j_1) => _
    rw [h2]
    cases beta with
    | none => rfl
    | some β =>
      show ROps.fma β C[j.val] _ = _ + β * C[j.val]
      show β * C[j.val] + _ = _ + β * C[j.val]
      exact add_comm _ _
  · rfl

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`gemmNew` is `gemmNewRef`**, in every model, entry by entry: both are `alpha` times the same fused fold over
`k` of the gathered entries. -/
theorem gemmNew_eq {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    gemmNew alpha A amap B bmap tune = gemmNewRef alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  have hg : g.val < bs.numel * (is.numel * js.numel) := g.isLt
  have hIJ : 0 < is.numel * js.numel := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hg; omega
  have hI : 0 < is.numel := Nat.pos_of_mul_pos_right hIJ
  have hJ : 0 < js.numel := Nat.pos_of_mul_pos_left hIJ
  have hb : g.val / (is.numel * js.numel) < bs.numel := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  have hi : g.val / js.numel % is.numel < is.numel := Nat.mod_lt _ hI
  have hj : g.val % js.numel < js.numel := Nat.mod_lt _ hJ
  have hpos : g.val / (is.numel * js.numel) * (is.numel * js.numel) + g.val / js.numel % is.numel * js.numel
      + g.val % js.numel = g.val := by
    have h1 := Nat.div_add_mod g.val js.numel
    have h2 := Nat.div_add_mod (g.val / js.numel) is.numel
    have h3 : g.val / (is.numel * js.numel) = g.val / js.numel / is.numel := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [h3]
    calc g.val / js.numel / is.numel * (is.numel * js.numel) + g.val / js.numel % is.numel * js.numel
          + g.val % js.numel
        = js.numel * (is.numel * (g.val / js.numel / is.numel) + g.val / js.numel % is.numel)
          + g.val % js.numel := by ring
      _ = g.val := by rw [h2, h1]
  have hd : g.val / (is.numel * js.numel) * (is.numel * js.numel) + g.val / js.numel % is.numel * js.numel
      + g.val % js.numel < (bs.prod (is.prod js)).numel := by rw [hpos]; exact g.isLt
  have key : (gemmNew alpha A amap B bmap tune)[g]
      = alpha * Gemm.entry (Gemm.drop (operandD A amap).view (g.val / (is.numel * js.numel) * (is.numel * ks.numel)))
          (Gemm.drop (operandD B bmap).view (g.val / (is.numel * js.numel) * (ks.numel * js.numel)))
          js.numel ks.numel (g.val / js.numel % is.numel) (g.val % js.numel) ks.numel := by
    have hgd : g = ⟨_, hd⟩ := Fin.ext hpos.symm
    refine (congrArg (fun x : Fin _ => (gemmNew alpha A amap B bmap tune)[x]) hgd).trans ?_
    unfold gemmNew
    split
    · exact getElem_gemmRunD _ true _ _ _ _ _ alpha _ _ _ _ _ _ _ hb hi hj hd
    · exact getElem_gemmRunD _ false _ _ _ _ _ alpha _ _ _ _ _ _ _ hb hi hj hd
  rw [key, getElem_gemmNewRef, entry_eq_fmaSum]
  congr 1
  refine fmaSum_congr ks.numel fun k hk => ⟨?_, ?_⟩
  · rw [Gemm.Lemmas.read_drop, read_operandD _ _ _ (Gemm.Lemmas.slot_lt hb (Gemm.Lemmas.slot_lt hi hk)),
      Nat.add_assoc]
  · rw [Gemm.Lemmas.read_drop, read_operandD _ _ _ (Gemm.Lemmas.slot_lt hb (Gemm.Lemmas.slot_lt hk hj)),
      Nat.add_assoc]

/-- **`gemm` is `gemmRef`**, in every model. -/
theorem gemm_eq {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (tune : DeviceTune := {}) :
    gemm alpha beta A amap B bmap C cmap hc tune = gemmRef alpha beta A amap B bmap C cmap hc := by
  unfold gemm gemmRef
  rw [gemmNew_eq alpha A amap B bmap tune]

end

end NumLean.KernelLang.Ops.Internal
