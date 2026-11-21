module

public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# The rank-one update through NumLean's layouts of any rank: the proofs

The theorems about `gerR` (`Ops/Ger.lean`), in the namespace `Ops.Lemmas`; `Ops/GerLemmas.lean` lists the ones to
use.

* `getElem_gerR_dest`: the entry at the position of the index `(i, j)`;
* `getElem_gerR_other`: an entry outside the layout of `A` is the entry of `A`;
* `getElem_gerR`: every entry of the result, in every model, in the form of NumLean's `getElem_tensorGer` with the
  fused product;
* `gerR_eq_tensorGer`: over `ℝ`, `gerR` is NumLean's `tensorGer`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor


variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `gerR` at the position of the index `(i, j)`.** -/
theorem getElem_gerR_dest {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective)
    (ti : FinHTuple rows) (tj : FinHTuple cols) (j : Fin an)
    (hj : (amap.eval (ti.prod tj).val).toScalar = j.val) :
    (gerR alpha x xmap y ymap A amap ha)[j]
      = ROps.fma (alpha * x[xmap ti.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ ti.isLt))
          (y[ymap tj.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ tj.isLt)) A[j] := by
  -- the work item of the index
  have hlt := (IndexType.toFin (ti.prod tj)).isLt
  have hft : IndexType.fromFin (I := FinHTuple (rows.prod cols)) ⟨(IndexType.toFin (ti.prod tj)).val, hlt⟩
      = ti.prod tj := IndexType.fromFin_toFin _
  have hpos := ger_posA amap (IndexType.toFin (ti.prod tj)).val hlt
  rw [hft, hj] at hpos
  have hJ : 0 < cols.numel := (IndexType.toFin tj).pos
  have hdiv : (((IndexType.toFin (ti.prod tj)).val : Nat) : Int).tdiv (gerInts amap 0) = ((IndexType.toFin ti).val : Nat) := by
    show (((IndexType.toFin (ti.prod tj)).val : Nat) : Int).tdiv ((cols.numel : Nat) : Int) = _
    rw [← Int.ofNat_tdiv, Axes.Lemmas.toFin_prod, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt (IndexType.toFin tj).isLt,
      Nat.zero_add]
  have hmod : (((IndexType.toFin (ti.prod tj)).val : Nat) : Int).tmod (gerInts amap 0) = ((IndexType.toFin tj).val : Nat) := by
    show (((IndexType.toFin (ti.prod tj)).val : Nat) : Int).tmod ((cols.numel : Nat) : Int) = _
    rw [← Int.ofNat_tmod, Axes.Lemmas.toFin_prod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (IndexType.toFin tj).isLt]
  unfold gerR
  refine (StoreKernel.Lemmas.getElem_runInPlace (gerN (Layout.grid1 amap).dims.length) _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), (AnyBuf.ofTensor (Layout.gather y ymap), ())))
    (Layout.grid1 amap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.gerN_destAt (Layout.grid1 amap).dims.length alpha (gerInts amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor (Layout.gather x xmap)).view (AnyBuf.ofTensor (Layout.gather y ymap)).view (Layout.grid1 amap)
    (IndexType.toFin (ti.prod tj)).val 0
  have hv := Update.Lemmas.gerN_valAt (Layout.grid1 amap).dims.length alpha (gerInts amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor (Layout.gather x xmap)).view (AnyBuf.ofTensor (Layout.gather y ymap)).view (Layout.grid1 amap)
    (IndexType.toFin (ti.prod tj)).val 0
  rw [hpos] at hd
  rw [hpos, hdiv, hmod, Layout.Lemmas.read_gather, Layout.Lemmas.read_gather, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (gerN (Layout.grid1 amap).dims.length)
    (alpha, Env.ints (gerInts amap) _)
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor (Layout.gather x xmap)).view,
      ((AnyBuf.ofTensor (Layout.gather y ymap)).view, ()))) (Layout.grid1 amap) an
    (Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (ger_posA_inj amap ha)) (initFn A)
    (i := (IndexType.toFin (ti.prod tj)).val) (s := 0) hlt (by rw [Update.Lemmas.gerN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `gerR` outside the layout of `A` is the entry of `A`.** -/
theorem getElem_gerR_other {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) (j : Fin an)
    (hno : ∀ t : FinHTuple (rows.prod cols), (amap.eval t.val).toScalar ≠ j.val) :
    (gerR alpha x xmap y ymap A amap ha)[j] = A[j] := by
  unfold gerR
  refine (StoreKernel.Lemmas.getElem_runInPlace (gerN (Layout.grid1 amap).dims.length) _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), (AnyBuf.ofTensor (Layout.gather y ymap), ())))
    (Layout.grid1 amap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (gerN (Layout.grid1 amap).dims.length)
    (alpha, Env.ints (gerInts amap) _)
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor (Layout.gather x xmap)).view,
      ((AnyBuf.ofTensor (Layout.gather y ymap)).view, ()))) (Layout.grid1 amap) an (initFn A) j.val
    fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin A j)
  rw [Update.Lemmas.gerN_destAt, ger_posA amap i hi]
  intro h
  exact hno _ (by exact_mod_cast h)

open Classical in
/-- **Every entry of `gerR`, in the form of NumLean's `getElem_tensorGer`**: inside the range of the layout of `A`
the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the index `(i, j)` that goes to `idx`, outside it
`A[idx]`. -/
theorem getElem_gerR {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective)
    (idx : Nat) (hidx : idx < an) :
    (gerR alpha x xmap y ymap A amap ha)[idx]
      = if h : idx ∈ amap.rangeNat then
          ROps.fma
            (alpha * x[xmap (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).1.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
              (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).1.isLt))
            (y[ymap (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).2.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
              (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).2.isLt))
            A[idx]
        else A[idx] := by
  split
  · rename_i hi
    have hspec : (amap.eval (amap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have ht : amap.rangeNatInv idx hi
        = (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx hi)).1.prod
            (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx hi)).2 :=
      ((FinHTuple.prodEquiv rows cols).symm_apply_apply _).symm
    rw [ht] at hspec
    exact getElem_gerR_dest alpha x xmap y ymap A amap ha _ _ ⟨idx, hidx⟩ hspec
  · rename_i hi
    exact getElem_gerR_other alpha x xmap y ymap A amap ha ⟨idx, hidx⟩ fun t he => hi ⟨t, he⟩

open Classical in
/-- **Over `ℝ`, `gerR` is NumLean's `tensorGer`**, for layouts of any rank. -/
theorem gerR_eq_tensorGer {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ]
    {an xn yn : Nat} (alpha : ℝ) (x : ℝ^[xn]) (xmap : Layout rows h(xn)) (y : ℝ^[yn]) (ymap : Layout cols h(yn))
    (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerR alpha x xmap y ymap A amap ha = TensorRingOps.tensorGer (Ks := Rs) alpha x xmap y ymap A amap ha := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_gerR,
    TensorRingOps.getElem_tensorGer]
  split
  · exact add_comm _ _
  · rfl

end NumLean.KernelLang.Ops.Lemmas
