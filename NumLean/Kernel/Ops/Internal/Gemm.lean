module

public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Lib.GemmBatchLemmas
public import NumLean.Kernel.Lib.SliceLemmas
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
# The batched matrix product through NumLean's layouts of any rank: the proofs

The theorems about the operations of `Ops/Gemm.lean`, in the namespace `Ops.Lemmas`; `Ops/GemmLemmas.lean` lists
the ones to use.

* `getElem_gemmNewR`: in every model, the entry at the row-major position `g` is `alpha` times the fused fold over
  `k` of the gathered entries;
* `fmaSum_real`, `fmaSum_congr`, `entry_eq_fmaSum`: the fused fold (over `ℝ` the sum of the products; it depends on
  its terms below the count only; the entry of `Gemm.entry` is one);
* `gemmNewR_eq_tensorGemmNew`: over `ℝ`, `gemmNewR` is NumLean's `tensorGemmNew`;
* `getElem_scalAll` (with `Update.Lemmas.scalS_valAt`: what a work item of `scalS` stores), `lt_grid`,
  `read_sliceT`, `getElem_gemmPart`, `foldl_placeT`: the launches of the register-blocked product;
* `gemmNewFast_eq`, `gemmNewLoop_eq`, `gemmNew_eq`: the register-blocked products give the tensor of `gemmNewR`,
  in every model;
* `gemmR_eq_tensorGemm`: over `ℝ`, `gemmR` is NumLean's `tensorGemm`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **What a work item of `scalS` stores**: `a * y[yo + i ys]`. -/
theorem Update.Lemmas.scalS_valAt {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (a : R) (yo ys : Int) (y : BufView R .real) (n i s : Nat) :
    scalS.valAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i s = a * y.read (yo + (i : Int) * ys) := by
  simp only [scalS, StoreKernel.valAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval, RBin.eval]
  rfl

end NumLean.KernelLang

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor


variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of `gemmNewR`, in every model**: `alpha` times the fused fold over `k` of the products of the
gathered entries. -/
theorem getElem_gemmNewR {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (g : Fin (bs.prod (is.prod js)).numel) :
    (gemmNewR alpha A amap B bmap)[g]
      = alpha * Update.fmaSum
          (fun k => (AnyBuf.ofTensor (Layout.gather A amap)).view.read
            (((g.val / (is.numel * js.numel) * (is.numel * ks.numel) + g.val / js.numel % is.numel * ks.numel + k : Nat) : Int)))
          (fun k => (AnyBuf.ofTensor (Layout.gather B bmap)).view.read
            (((g.val / (is.numel * js.numel) * (ks.numel * js.numel) + k * js.numel + g.val % js.numel : Nat) : Int)))
          ks.numel := by
  unfold gemmNewR
  refine (ElemKernel.Lemmas.getElem_run gemmBatch _ _ (Fin (bs.prod (is.prod js)).numel) g).trans ?_
  exact gemmBatch.Lemmas.evalAt_eq is.numel js.numel ks.numel alpha _ _ g.val _

end

/-- Over `ℝ` the fused fold is the sum of the products. -/
theorem fmaSum_real (f g : Nat → ℝ) : ∀ n : Nat, Update.fmaSum f g n = ∑ k ∈ Finset.range n, f k * g k
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, ← fmaSum_real f g n]
    show f n * g n + _ = _
    ring

/-- **Over `ℝ`, `gemmNewR` is NumLean's `tensorGemmNew`**, for layouts over groups of axes of any rank. -/
theorem gemmNewR_eq_tensorGemmNew {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {an bn : Nat} (alpha : ℝ) (A : ℝ^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNewR alpha A amap B bmap = TensorRingOps.tensorGemmNew (Ks := Rs) false false alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  -- the index of the entry
  obtain ⟨t, rfl⟩ : ∃ t : FinHTuple (bs.prod (is.prod js)), g = IndexType.toFin t :=
    ⟨IndexType.fromFin g, (IndexType.toFin_fromFin g).symm⟩
  obtain ⟨⟨tb, tij⟩, ht⟩ : ∃ p : FinHTuple bs × FinHTuple (is.prod js), t = p.1.prod p.2 :=
    ⟨FinHTuple.prodEquiv _ _ t, ((FinHTuple.prodEquiv _ _).symm_apply_apply t).symm⟩
  obtain ⟨⟨ti, tj⟩, hij⟩ : ∃ p : FinHTuple is × FinHTuple js, tij = p.1.prod p.2 :=
    ⟨FinHTuple.prodEquiv _ _ tij, ((FinHTuple.prodEquiv _ _).symm_apply_apply tij).symm⟩
  subst hij; subst ht
  rw [TensorRingOps.getElem_tensorGemmNew, getElem_gemmNewR]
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

/-! ### One matrix: the register-blocked product computes the same entries -/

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

/-- **Without a batch the register-blocked product is the batched product, entry by entry, in every model**: both
are `alpha` times the same fused fold over `k`. -/
theorem gemmNewFast_eq {an bn : Nat} (hb : bs.numel = 1) (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (zero : R^[(bs.prod (is.prod js)).numel]) :
    gemmNewFast alpha A amap B bmap zero = gemmNewR alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  have hN : (bs.prod (is.prod js)).numel = is.numel * js.numel := by
    show bs.numel * (is.numel * js.numel) = _
    rw [hb, Nat.one_mul]
  have hg : g.val < is.numel * js.numel := hN ▸ g.isLt
  have hJ : 0 < js.numel := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hg; omega
  have hi : g.val / js.numel < is.numel := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  have hj : g.val % js.numel < js.numel := Nat.mod_lt _ hJ
  have hpos : g.val / js.numel * js.numel + g.val % js.numel = g.val := Nat.div_add_mod' g.val js.numel
  unfold gemmNewFast
  rw [getElem_scalAll alpha _ g, getElem_gemmNewR]
  congr 1
  have hstore := Gemm.Lemmas.reg_store_mem 16 16 2 2 4 4 (by decide) (by decide) is.numel js.numel ks.numel
    ((is.numel + 128 - 1) / 128) ((js.numel + 128 - 1) / 128)
    (AnyBuf.ofTensor (Layout.gather A amap)).view (AnyBuf.ofTensor (Layout.gather B bmap)).view
    (g.val / js.numel) (g.val % js.numel) hi hj
    (lt_grid (by decide) hi) (lt_grid (by decide) hj)
  rw [hpos] at hstore
  have key := Kernel.Lemmas.getElem_run_of_store gemmRegStd
    ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), ())))
    (AnyBuf.ofTensor (Layout.gather A amap), (AnyBuf.ofTensor (Layout.gather B bmap), ()))
    [(is.numel + 128 - 1) / 128, (js.numel + 128 - 1) / 128] zero
    (Gemm.Lemmas.reg_independent 16 16 2 2 4 4 (by decide) (by decide) _ _ _ _ _ _ _ _) g.val _ g.isLt hstore
  rw [key, entry_eq_fmaSum]
  have d1 : g.val / (is.numel * js.numel) = 0 := Nat.div_eq_of_lt hg
  have d2 : g.val / js.numel % is.numel = g.val / js.numel := Nat.mod_eq_of_lt hi
  rw [d1, d2]
  simp

omit [KernelOps R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The fused sum depends on its terms below the count only. -/
theorem fmaSum_congr {f g f' g' : Nat → R} : ∀ (n : Nat), (∀ k, k < n → f k = f' k ∧ g k = g' k) →
    Update.fmaSum f g n = Update.fmaSum f' g' n
  | 0, _ => rfl
  | n + 1, h => by
    show ROps.fma (f n) (g n) (Update.fmaSum f g n) = ROps.fma (f' n) (g' n) (Update.fmaSum f' g' n)
    rw [(h n (by omega)).1, (h n (by omega)).2, fmaSum_congr n fun k hk => h k (by omega)]

/-- A slice read inside it: the tensor read at the offset plus the position. -/
theorem read_sliceT {n : Nat} (off len : Nat) (x : R^[n]) (t : Nat) (ht : t < len) :
    (AnyBuf.ofTensor (sliceT off len x)).view.read ((t : Nat) : Int)
      = (AnyBuf.ofTensor x).view.read (((off + t : Nat)) : Int) := by
  rw [AnyBuf.Lemmas.read_ofTensor _ ⟨t, ht⟩, KernelLang.Lemmas.getElem_sliceT]

/-- **The entries of the product of one batch element, in every model**: the fused fold over `k` of the entries of
the gathered operands of that batch element. -/
theorem getElem_gemmPart {na nb : Nat} (I J K : Nat) (GA : R^[na]) (GB : R^[nb]) (b : Nat) (zeroB : R^[I * J])
    (r : Fin (I * J)) :
    (gemmPart I J K GA GB b zeroB)[r]
      = Update.fmaSum
          (fun k => (AnyBuf.ofTensor GA).view.read (((b * (I * K) + r.val / J * K + k : Nat)) : Int))
          (fun k => (AnyBuf.ofTensor GB).view.read (((b * (K * J) + k * J + r.val % J : Nat)) : Int)) K := by
  have hr : r.val < J * I := Nat.lt_of_lt_of_eq r.isLt (Nat.mul_comm I J)
  have hJ : 0 < J := by
    have h2 : ∃ rv : Nat, rv < J * I := ⟨r.val, hr⟩
    obtain ⟨rv, h2⟩ := h2
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at h2; omega
  have hi : r.val / J < I := Nat.div_lt_of_lt_mul hr
  have hj : r.val % J < J := Nat.mod_lt _ hJ
  have hpos : r.val / J * J + r.val % J = r.val := Nat.div_add_mod' r.val J
  have hstore := Gemm.Lemmas.reg_store_mem 16 16 2 2 4 4 (by decide) (by decide) I J K
    ((I + 128 - 1) / 128) ((J + 128 - 1) / 128)
    (AnyBuf.ofTensor (sliceT (b * (I * K)) (I * K) GA)).view (AnyBuf.ofTensor (sliceT (b * (K * J)) (K * J) GB)).view
    (r.val / J) (r.val % J) hi hj (lt_grid (by decide) hi) (lt_grid (by decide) hj)
  rw [hpos] at hstore
  have key := Kernel.Lemmas.getElem_run_of_store gemmRegStd ((I : Int), ((J : Int), ((K : Int), ())))
    (AnyBuf.ofTensor (sliceT (b * (I * K)) (I * K) GA), (AnyBuf.ofTensor (sliceT (b * (K * J)) (K * J) GB), ()))
    [(I + 128 - 1) / 128, (J + 128 - 1) / 128] zeroB
    (Gemm.Lemmas.reg_independent 16 16 2 2 4 4 (by decide) (by decide) _ _ _ _ _ _ _ _) r.val _ r.isLt hstore
  unfold gemmPart
  rw [key, entry_eq_fmaSum]
  refine fmaSum_congr K fun k hk => ⟨?_, ?_⟩
  · have hlt : r.val / J * K + k < I * K := by
      calc r.val / J * K + k < r.val / J * K + K := by omega
        _ = (r.val / J + 1) * K := by ring
        _ ≤ I * K := Nat.mul_le_mul_right _ hi
    rw [read_sliceT _ _ GA _ hlt, Nat.add_assoc]
  · have hlt : k * J + r.val % J < K * J := by
      calc k * J + r.val % J < k * J + J := by omega
        _ = (k + 1) * J := by ring
        _ ≤ K * J := Nat.mul_le_mul_right _ hk
    rw [read_sliceT _ _ GB _ hlt, Nat.add_assoc]

/-- **Parts put one after the other**: after the parts `0, …, n - 1` (of `M` entries each) are put at their
places, an entry below `n M` is the entry of its part, and the others are those of the tensor. -/
theorem foldl_placeT {M N : Nat} (Q : Nat → R^[M]) (P0 : R^[N]) : ∀ (n : Nat) (g : Fin N),
    ((List.range n).foldl (fun (P : R^[N]) b => placeT (b * M) (Q b) P) P0)[g]
      = if h : g.val < n * M then
          (Q (g.val / M))[(⟨g.val % M, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega)⟩ : Fin M)]
        else P0[g]
  | 0, g => by simp
  | n + 1, g => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, KernelLang.Lemmas.getElem_placeT,
      foldl_placeT Q P0 n g]
    by_cases h1 : n * M ≤ g.val ∧ g.val < n * M + M
    · have h2 : g.val < (n + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; exact h1.2
      have hM : 0 < M := by omega
      have hq : g.val / M = n := Nat.div_eq_of_lt_le h1.1 h2
      have hr : g.val % M = g.val - n * M := by
        have := Nat.div_add_mod g.val M
        rw [hq, Nat.mul_comm] at this
        omega
      rw [dite_eq_left h1, dite_eq_left h2]
      simp only [hq, hr]
    · rw [dite_eq_right h1]
      by_cases h3 : g.val < n * M
      · have h2 : g.val < (n + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [dite_eq_left h3, dite_eq_left h2]
      · have h2 : ¬ g.val < (n + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [dite_eq_right h3, dite_eq_right h2]

/-- **The batched product by the register-blocked kernel is the batched product, entry by entry, in every
model.** -/
theorem gemmNewLoop_eq {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (zero : R^[(bs.prod (is.prod js)).numel]) :
    gemmNewLoop alpha A amap B bmap zero = gemmNewR alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  have hN : g.val < bs.numel * (is.numel * js.numel) := g.isLt
  unfold gemmNewLoop
  simp only []
  rw [getElem_scalAll, getElem_gemmNewR, foldl_placeT, dite_eq_left hN, getElem_gemmPart]
  congr 1
  refine fmaSum_congr _ fun k _ => ⟨?_, ?_⟩
  · rw [Nat.mod_mul_left_div_self]
  · rw [Nat.mod_mul_left_mod]

/-- **`gemmNew` is `gemmNewR`, in every model**: whichever of the three products it runs. -/
theorem gemmNew_eq {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (zero : R^[(bs.prod (is.prod js)).numel]) :
    gemmNew alpha A amap B bmap zero = gemmNewR alpha A amap B bmap := by
  unfold gemmNew
  split
  · exact gemmNewFast_eq ‹_› alpha A amap B bmap zero
  · split
    · exact gemmNewLoop_eq alpha A amap B bmap zero
    · rfl

end

/-! ### Into a destination layout: `tensorGemm` -/

open Classical in
/-- **Over `ℝ`, `gemmR` is NumLean's `tensorGemm`**: for layouts over groups of axes of any rank, any batch, and
`beta` given or not. -/
theorem gemmR_eq_tensorGemm {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ]
    [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {an bn cn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : ℝ^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective)
    (zero : ℝ^[(bs.prod (is.prod js)).numel]) :
    gemmR alpha beta A amap B bmap C cmap hc zero
      = TensorRingOps.tensorGemm (Ks := Rs) false false alpha beta A amap B bmap C cmap hc := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold gemmR
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    getElem_scatterOpt, TensorRingOps.getElem_tensorGemm,
    gemmNew_eq, gemmNewR_eq_tensorGemmNew (Rs := Rs)]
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

end NumLean.KernelLang.Ops.Lemmas
