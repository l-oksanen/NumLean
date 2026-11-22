module

public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Lib.Gemm
public import NumLean.Kernel.Lib.GemmBatchLemmas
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
* `getElem_scalAll`, `lt_grid`: the scaling in place, and the grid of `⌈n / b⌉` tiles of `b` covers `n`;
* `gemmR_eq_tensorGemm`: over `ℝ`, `gemmR` is NumLean's `tensorGemm`.
-/

@[expose] public section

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

/-! ### The launches and the fused fold -/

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

/-! ### Into a destination layout: `tensorGemm` -/

open Classical in
/-- **Over `ℝ`, `gemmR` is NumLean's `tensorGemm`**: for layouts over groups of axes of any rank, any batch, and
`beta` given or not. -/
theorem gemmR_eq_tensorGemm {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ]
    [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {an bn cn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : ℝ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : ℝ^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    gemmR alpha beta A amap B bmap C cmap hc
      = TensorRingOps.tensorGemm (Ks := Rs) false false alpha beta A amap B bmap C cmap hc := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold gemmR
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    getElem_scatterOpt, TensorRingOps.getElem_tensorGemm, gemmNewR_eq_tensorGemmNew (Rs := Rs)]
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
