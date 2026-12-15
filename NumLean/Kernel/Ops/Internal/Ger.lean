/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# The rank-one update: the proofs

The proofs of the theorems of `Ops/GerLemmas.lean`, in the namespace `Ops.Internal`.

* `getElem_gerGathered_dest`, `getElem_gerGathered_other`, `getElem_gerGathered`: every entry of `gerGathered`,
  in every model, in the form of NumLean's `getElem_tensorGer` with the fused product; `gerGathered_eq_tensorGer`:
  over `ℝ` it is NumLean's `tensorGer`;
* `getElem_gerRowsMat…`, `getElem_gerColsMat…`, `getElem_gerByEntryMat…`: every entry of the launches for a
  matrix, in the form of `getElem_gerGathered`;
* `gerRowsMat_eq`, `gerColsMat_eq`, `gerByRowsMat_eq`, `gerByRows_eq`, `gerByEntryMat_eq`, `gerByEntry_eq`: the
  launches for a matrix, and `gerByRows` and `gerByEntry`, are `gerGathered`; `gerByEntryMat_eq_gerRowsMat`,
  `gerByEntry_eq_gerByRows`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

/-! ### `gerGathered` -/

section Gathered

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `gerGathered` at the position of the index `(i, j)`.** -/
theorem getElem_gerGathered_dest {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective)
    (ti : FinHTuple rows) (tj : FinHTuple cols) (j : Fin an)
    (hj : (amap.eval (ti.prod tj).val).toScalar = j.val) :
    (gerGathered alpha x xmap y ymap A amap ha)[j]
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
  unfold gerGathered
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

/-- **An entry of `gerGathered` outside the layout of `A` is the entry of `A`.** -/
theorem getElem_gerGathered_other {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) (j : Fin an)
    (hno : ∀ t : FinHTuple (rows.prod cols), (amap.eval t.val).toScalar ≠ j.val) :
    (gerGathered alpha x xmap y ymap A amap ha)[j] = A[j] := by
  unfold gerGathered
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
/-- **Every entry of `gerGathered`, in the form of NumLean's `getElem_tensorGer`**: inside the range of the layout of `A`
the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the index `(i, j)` that goes to `idx`, outside it
`A[idx]`. -/
theorem getElem_gerGathered {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective)
    (idx : Nat) (hidx : idx < an) :
    (gerGathered alpha x xmap y ymap A amap ha)[idx]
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
    exact getElem_gerGathered_dest alpha x xmap y ymap A amap ha _ _ ⟨idx, hidx⟩ hspec
  · rename_i hi
    exact getElem_gerGathered_other alpha x xmap y ymap A amap ha ⟨idx, hidx⟩ fun t he => hi ⟨t, he⟩

open Classical in
/-- **Over `ℝ`, `gerGathered` is NumLean's `tensorGer`**, for layouts of any rank. -/
theorem gerGathered_eq_tensorGer {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ]
    {an xn yn : Nat} (alpha : ℝ) (x : ℝ^[xn]) (xmap : Layout rows h(xn)) (y : ℝ^[yn]) (ymap : Layout cols h(yn))
    (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerGathered alpha x xmap y ymap A amap ha = TensorRingOps.tensorGer (Ks := Rs) alpha x xmap y ymap A amap ha := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_gerGathered,
    TensorRingOps.getElem_tensorGer]
  split
  · exact add_comm _ _
  · rfl

end Gathered

/-! ### By rows or by columns -/

section Rows

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- `gerRowsMat` is the launch of `gerRows` on the tuples of its operands. -/
theorem gerRowsMat_eq_run {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) :
    gerRowsMat alpha x xmap y ymap A amap ha
      = gerRows.runInPlace (K := gerRowsK)
        (alpha, ((J : Int), (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
          (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ())))))))))
        (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (I : Grid) .here
        (Update.Lemmas.gerRows_independent alpha J _ _ _ _ _ _ _ _ _ _ _ an (Layout.Lemmas.mat_inj amap ha))
        (Update.Lemmas.gerRows_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an) := by
  refine (StoreKernel.Lemmas.runOperands_eq ..).trans ?_
  symm
  exact StoreKernel.Lemmas.runInPlace_eq_eval _ _ _ _ _ _ _ gerRowsK rfl

/-- **The entry of `gerRowsMat` at the position of the index `(i, j)`**: the fused
`(alpha * x[xmap i]) * y[ymap j] + A[amap (i, j)]`. -/
theorem getElem_gerRowsMat_dest {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (ti : FinHTuple (.leaf I)) (tj : FinHTuple (.leaf J)) (j : Fin an)
    (hj : (amap.eval (ti.prod tj).val).toScalar = j.val) :
    (gerRowsMat alpha x xmap y ymap A amap ha)[j]
      = ROps.fma (alpha * x[xmap ti.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ ti.isLt))
          (y[ymap tj.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ tj.isLt)) A[j] := by
  obtain ⟨vi, hvi⟩ := ti
  obtain ⟨vj, hvj⟩ := tj
  cases vi with | leaf i =>
  cases vj with | leaf s =>
  have hi : i < I := hvi
  have hs : s < J := hvj
  have hpos : Layout.offZ amap + (i : Int) * Layout.rowStride amap + (s : Int) * Layout.colStride amap = ((j.val : Nat) : Int) := by
    rw [← Layout.Lemmas.pos_mat]
    exact congrArg (fun k : Nat => (k : Int)) hj
  have hx : (AnyBuf.ofTensor x).view.read (Layout.offZ xmap + (i : Int) * Layout.leafStride xmap)
      = x[xmap (.leaf i)]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi) := by
    rw [← Layout.Lemmas.pos_vec]
    exact AnyBuf.Lemmas.read_ofTensor x ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi⟩
  have hy : (AnyBuf.ofTensor y).view.read (Layout.offZ ymap + (s : Int) * Layout.leafStride ymap)
      = y[ymap (.leaf s)]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj) := by
    rw [← Layout.Lemmas.pos_vec]
    exact AnyBuf.Lemmas.read_ofTensor y ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj⟩
  rw [gerRowsMat_eq_run]
  refine (StoreKernel.Lemmas.getElem_runInPlace gerRows _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (I : Grid) .here _ _ j).trans ?_
  have hd := Update.Lemmas.gerRows_destAt alpha (J : Int) (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap)
    (Layout.leafStride ymap) (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (I : Grid) i s
  have hv := Update.Lemmas.gerRows_valAt alpha (J : Int) (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap)
    (Layout.leafStride ymap) (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (I : Grid) i s
  rw [hpos] at hd
  rw [hpos, hx, hy, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest gerRows
    (alpha, ((J : Int), (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ()))) (I : Grid) an
    (Update.Lemmas.gerRows_independent alpha J _ _ _ _ _ _ _ _ _ _ _ an (Layout.Lemmas.mat_inj amap ha)) (initFn A)
    (i := i) (s := s) hi (by rw [Update.Lemmas.gerRows_countAt]; exact hs)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `gerRowsMat` outside the layout of `A` is the entry of `A`.** -/
theorem getElem_gerRowsMat_other {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (j : Fin an)
    (hno : ∀ t : FinHTuple (.prod (.leaf I) (.leaf J)), (amap.eval t.val).toScalar ≠ j.val) :
    (gerRowsMat alpha x xmap y ymap A amap ha)[j] = A[j] := by
  rw [gerRowsMat_eq_run]
  refine (StoreKernel.Lemmas.getElem_runInPlace gerRows _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (I : Grid) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched gerRows
    (alpha, ((J : Int), (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ()))) (I : Grid) an
    (initFn A) j.val fun i s hi hs => ?_).trans (KernelLang.Lemmas.initFn_fin A j)
  rw [Update.Lemmas.gerRows_countAt] at hs
  rw [Update.Lemmas.gerRows_destAt, ← Layout.Lemmas.pos_mat]
  intro he
  exact hno ⟨.prod (.leaf i) (.leaf s), ⟨hi, hs⟩⟩ (by exact_mod_cast he)

open Classical in
/-- **Every entry of `gerRowsMat`, in the form of `getElem_gerGathered`** (NumLean's `getElem_tensorGer` with the fused
product): inside the range of the layout of `A` the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the
index `(i, j)` that goes to `idx`, outside it `A[idx]`. -/
theorem getElem_gerRowsMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (gerRowsMat alpha x xmap y ymap A amap ha)[idx]
      = if h : idx ∈ amap.rangeNat then
          ROps.fma
            (alpha * x[xmap (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).1.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
              (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).1.isLt))
            (y[ymap (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).2.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
              (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).2.isLt))
            A[idx]
        else A[idx] := by
  split
  · rename_i hi
    have hspec : (amap.eval (amap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have ht : amap.rangeNatInv idx hi
        = (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx hi)).1.prod
            (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx hi)).2 :=
      ((FinHTuple.prodEquiv (.leaf I) (.leaf J)).symm_apply_apply _).symm
    rw [ht] at hspec
    exact getElem_gerRowsMat_dest alpha x xmap y ymap A amap ha _ _ ⟨idx, hidx⟩ hspec
  · rename_i hi
    exact getElem_gerRowsMat_other alpha x xmap y ymap A amap ha ⟨idx, hidx⟩ fun t he => hi ⟨t, he⟩

/-- `gerColsMat` is the launch of `gerCols` on the tuples of its operands. -/
theorem gerColsMat_eq_run {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) :
    gerColsMat alpha x xmap y ymap A amap ha
      = gerCols.runInPlace (K := gerColsK)
        (alpha, ((I : Int), (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
          (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ())))))))))
        (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (J : Grid) .here
        (Update.Lemmas.gerCols_independent alpha I _ _ _ _ _ _ _ _ _ _ _ an (Lemmas.gerCols_dest_inj amap ha))
        (Update.Lemmas.gerCols_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an) := by
  refine (StoreKernel.Lemmas.runOperands_eq ..).trans ?_
  symm
  exact StoreKernel.Lemmas.runInPlace_eq_eval _ _ _ _ _ _ _ gerColsK rfl

/-- **The entry of `gerColsMat` at the position of the index `(i, j)`**: the fused
`(alpha * x[xmap i]) * y[ymap j] + A[amap (i, j)]`. -/
theorem getElem_gerColsMat_dest {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (ti : FinHTuple (.leaf I)) (tj : FinHTuple (.leaf J)) (j : Fin an)
    (hj : (amap.eval (ti.prod tj).val).toScalar = j.val) :
    (gerColsMat alpha x xmap y ymap A amap ha)[j]
      = ROps.fma (alpha * x[xmap ti.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ ti.isLt))
          (y[ymap tj.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ tj.isLt)) A[j] := by
  obtain ⟨vi, hvi⟩ := ti
  obtain ⟨vj, hvj⟩ := tj
  cases vi with | leaf i =>
  cases vj with | leaf s =>
  have hi : i < I := hvi
  have hs : s < J := hvj
  have hpos : Layout.offZ amap + (i : Int) * Layout.rowStride amap + (s : Int) * Layout.colStride amap = ((j.val : Nat) : Int) := by
    rw [← Layout.Lemmas.pos_mat]
    exact congrArg (fun k : Nat => (k : Int)) hj
  have hx : (AnyBuf.ofTensor x).view.read (Layout.offZ xmap + (i : Int) * Layout.leafStride xmap)
      = x[xmap (.leaf i)]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi) := by
    rw [← Layout.Lemmas.pos_vec]
    exact AnyBuf.Lemmas.read_ofTensor x ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi⟩
  have hy : (AnyBuf.ofTensor y).view.read (Layout.offZ ymap + (s : Int) * Layout.leafStride ymap)
      = y[ymap (.leaf s)]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj) := by
    rw [← Layout.Lemmas.pos_vec]
    exact AnyBuf.Lemmas.read_ofTensor y ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj⟩
  rw [gerColsMat_eq_run]
  refine (StoreKernel.Lemmas.getElem_runInPlace gerCols _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (J : Grid) .here _ _ j).trans ?_
  have hd := Update.Lemmas.gerCols_destAt alpha (I : Int) (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap)
    (Layout.leafStride ymap) (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (J : Grid) s i
  have hv := Update.Lemmas.gerCols_valAt alpha (I : Int) (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap)
    (Layout.leafStride ymap) (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (J : Grid) s i
  rw [hpos] at hd
  rw [hpos, hx, hy, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest gerCols
    (alpha, ((I : Int), (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ()))) (J : Grid) an
    (Update.Lemmas.gerCols_independent alpha I _ _ _ _ _ _ _ _ _ _ _ an (gerCols_dest_inj amap ha)) (initFn A)
    (i := s) (s := i) hs (by rw [Update.Lemmas.gerCols_countAt]; exact hi)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `gerColsMat` outside the layout of `A` is the entry of `A`.** -/
theorem getElem_gerColsMat_other {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (j : Fin an)
    (hno : ∀ t : FinHTuple (.prod (.leaf I) (.leaf J)), (amap.eval t.val).toScalar ≠ j.val) :
    (gerColsMat alpha x xmap y ymap A amap ha)[j] = A[j] := by
  rw [gerColsMat_eq_run]
  refine (StoreKernel.Lemmas.getElem_runInPlace gerCols _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (J : Grid) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched gerCols
    (alpha, ((I : Int), (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ()))) (J : Grid) an
    (initFn A) j.val fun i s hi hs => ?_).trans (KernelLang.Lemmas.initFn_fin A j)
  rw [Update.Lemmas.gerCols_countAt] at hs
  rw [Update.Lemmas.gerCols_destAt, ← Layout.Lemmas.pos_mat]
  intro he
  exact hno ⟨.prod (.leaf s) (.leaf i), ⟨hs, hi⟩⟩ (by exact_mod_cast he)

open Classical in
/-- **Every entry of `gerColsMat`, in the form of `getElem_gerGathered`** (NumLean's `getElem_tensorGer` with the fused
product): inside the range of the layout of `A` the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the
index `(i, j)` that goes to `idx`, outside it `A[idx]`. -/
theorem getElem_gerColsMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (gerColsMat alpha x xmap y ymap A amap ha)[idx]
      = if h : idx ∈ amap.rangeNat then
          ROps.fma
            (alpha * x[xmap (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).1.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
              (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).1.isLt))
            (y[ymap (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).2.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
              (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).2.isLt))
            A[idx]
        else A[idx] := by
  split
  · rename_i hi
    have hspec : (amap.eval (amap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have ht : amap.rangeNatInv idx hi
        = (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx hi)).1.prod
            (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx hi)).2 :=
      ((FinHTuple.prodEquiv (.leaf I) (.leaf J)).symm_apply_apply _).symm
    rw [ht] at hspec
    exact getElem_gerColsMat_dest alpha x xmap y ymap A amap ha _ _ ⟨idx, hidx⟩ hspec
  · rename_i hi
    exact getElem_gerColsMat_other alpha x xmap y ymap A amap ha ⟨idx, hidx⟩ fun t he => hi ⟨t, he⟩

/-- **The launch by rows is `gerGathered`** for a matrix: the same entries, in every model. -/
theorem gerRowsMat_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerRowsMat alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_gerRowsMat,
    getElem_gerGathered]

/-- **The launch by columns is `gerGathered`** for a matrix: the same entries, in every model. -/
theorem gerColsMat_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerColsMat alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_gerColsMat,
    getElem_gerGathered]

/-- **The launch of a matrix, by rows or by columns, is `gerGathered`.** -/
theorem gerByRowsMat_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerByRowsMat alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha := by
  unfold gerByRowsMat
  split
  · exact gerRowsMat_eq alpha x xmap y ymap A amap ha
  · exact gerColsMat_eq alpha x xmap y ymap A amap ha

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- `gerGathered` reads its vectors only through their gathered entries. -/
theorem gerGathered_congr {xn' yn' : Nat} {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn))
    (y : R^[yn]) (ymap : Layout cols h(yn)) (x' : R^[xn']) (xmap' : Layout rows h(xn')) (y' : R^[yn'])
    (ymap' : Layout cols h(yn')) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective)
    (hx : Layout.gather x xmap = Layout.gather x' xmap') (hy : Layout.gather y ymap = Layout.gather y' ymap') :
    gerGathered alpha x xmap y ymap A amap ha = gerGathered alpha x' xmap' y' ymap' A amap ha := by
  -- the launch as a function of the two gathered vectors
  let F : R^[rows.numel] → R^[cols.numel] → R^[an] := fun gx gy =>
    (gerN (Layout.grid1 amap).dims.length).runInPlace (K := gerN.built _) (alpha, Env.ints (gerInts amap) _)
      (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, (AnyBuf.ofTensor gy, ()))) (Layout.grid1 amap) .here
      (Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (Lemmas.ger_posA_inj amap ha))
      (Update.Lemmas.gerN_inPlace _ alpha _ _ _ _ _ an)
  have h : F (Layout.gather x xmap) (Layout.gather y ymap) = F (Layout.gather x' xmap') (Layout.gather y' ymap') := by
    rw [hx, hy]
  exact h

/-- **`gerByRows` is `gerGathered`**: for a matrix the one launch stores what the gathers and the launch of `gerN` store,
entry by entry, in every model; for other shapes it is `gerGathered` by definition. So the theorems about `gerGathered` (the
equality with NumLean's `tensorGer` over the reals, the rounding bound) hold for `gerByRows`. -/
theorem gerByRows_eq {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByRows alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha := by
  unfold gerByRows
  split
  · split
    · exact (gerByRowsMat_eq alpha x _ _ _ A _ _).trans
        (gerGathered_congr alpha x _ _ _ x _ y _ A _ _ rfl (Layout.Lemmas.gather_gather_leaf y _))
    · split
      · exact (gerByRowsMat_eq alpha _ _ y _ A _ _).trans
          (gerGathered_congr alpha _ _ y _ x _ y _ A _ _ (Layout.Lemmas.gather_gather_leaf x _) rfl)
      · exact gerByRowsMat_eq alpha x _ y _ A _ _
  · rfl

end Rows

/-! ### A work item per entry -/

section Entry

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The row of the work item `i J + j` of a launch over the entries of a matrix with `J > j` columns: `i`. -/
theorem gerByEntry_div (i j J : Nat) (hj : j < J) : (i * J + j) / J = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

/-- The column of the work item `i J + j` of a launch over the entries of a matrix with `J > j` columns: `j`. -/
theorem gerByEntry_mod (i j J : Nat) (hj : j < J) : (i * J + j) % J = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- **The entry of `gerByEntryMat` at the position of the index `(i, j)`**: the fused
`(alpha * x[xmap i]) * y[ymap j] + A[amap (i, j)]`. -/
theorem getElem_gerByEntryMat_dest {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (ti : FinHTuple (.leaf I)) (tj : FinHTuple (.leaf J)) (j : Fin an)
    (hj : (amap.eval (ti.prod tj).val).toScalar = j.val) :
    (gerByEntryMat alpha x xmap y ymap A amap ha)[j]
      = ROps.fma (alpha * x[xmap ti.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ ti.isLt))
          (y[ymap tj.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ tj.isLt)) A[j] := by
  obtain ⟨vi, hvi⟩ := ti
  obtain ⟨vj, hvj⟩ := tj
  cases vi with | leaf i =>
  cases vj with | leaf s =>
  have hi : i < I := hvi
  have hs : s < J := hvj
  have hg : i * J + s < I * J := by
    have : (i + 1) * J ≤ I * J := Nat.mul_le_mul_right J hi
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hpos : Layout.offZ amap + (i : Int) * Layout.rowStride amap + (s : Int) * Layout.colStride amap = ((j.val : Nat) : Int) := by
    rw [← Layout.Lemmas.pos_mat]
    exact congrArg (fun k : Nat => (k : Int)) hj
  have hx : (AnyBuf.ofTensor x).view.read (Layout.offZ xmap + (i : Int) * Layout.leafStride xmap)
      = x[xmap (.leaf i)]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi) := by
    rw [← Layout.Lemmas.pos_vec]
    exact AnyBuf.Lemmas.read_ofTensor x ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi⟩
  have hy : (AnyBuf.ofTensor y).view.read (Layout.offZ ymap + (s : Int) * Layout.leafStride ymap)
      = y[ymap (.leaf s)]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj) := by
    rw [← Layout.Lemmas.pos_vec]
    exact AnyBuf.Lemmas.read_ofTensor y ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj⟩
  have hdest : Update.gerDest J (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) (i * J + s)
      = ((j.val : Nat) : Int) := by
    unfold Update.gerDest
    rw [gerByEntry_div i s J hs, gerByEntry_mod i s J hs, hpos]
  unfold gerByEntryMat
  refine (StoreKernel.Lemmas.getElem_runInPlace gerS _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (Grid.ofDims [I, J]) .here _ _ j).trans ?_
  have hd := Update.Lemmas.gerS_destAt alpha (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap)
    (Layout.leafStride ymap) (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view I J (i * J + s) 0
  have hv := Update.Lemmas.gerS_valAt alpha (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap)
    (Layout.leafStride ymap) (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view I J (i * J + s) 0
  rw [hdest] at hd
  rw [hdest, gerByEntry_div i s J hs, gerByEntry_mod i s J hs, hx, hy, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest gerS
    (alpha, (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ()))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ())))
    (Grid.ofDims [I, J]) an
    (Update.Lemmas.gerS_independent alpha _ _ _ _ _ _ _ _ _ _ I J an (gerByEntry_dest_inj amap ha)) (initFn A)
    (i := i * J + s) (s := 0) (by simpa [Grid.ofDims, axesSize] using hg)
    (by rw [Update.Lemmas.gerS_countAt]; exact Nat.one_pos)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `gerByEntryMat` outside the layout of `A` is the entry of `A`.** -/
theorem getElem_gerByEntryMat_other {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (j : Fin an)
    (hno : ∀ t : FinHTuple (.prod (.leaf I) (.leaf J)), (amap.eval t.val).toScalar ≠ j.val) :
    (gerByEntryMat alpha x xmap y ymap A amap ha)[j] = A[j] := by
  unfold gerByEntryMat
  refine (StoreKernel.Lemmas.getElem_runInPlace gerS _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (Grid.ofDims [I, J]) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched gerS
    (alpha, (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ()))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ())))
    (Grid.ofDims [I, J]) an (initFn A) j.val fun g s hg _ => ?_).trans (KernelLang.Lemmas.initFn_fin A j)
  have hg' : g < I * J := by simpa [Grid.ofDims, axesSize] using hg
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h => by simp [h] at hg'
  have hq : g / J < I := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  rw [Update.Lemmas.gerS_destAt]
  show Layout.offZ amap + ((g / J : Nat) : Int) * Layout.rowStride amap + ((g % J : Nat) : Int) * Layout.colStride amap ≠ _
  rw [← Layout.Lemmas.pos_mat]
  intro he
  exact hno ⟨.prod (.leaf (g / J)) (.leaf (g % J)), ⟨hq, Nat.mod_lt g hJ⟩⟩ (by exact_mod_cast he)

open Classical in
/-- **Every entry of `gerByEntryMat`, in the form of `getElem_gerGathered`** (NumLean's `getElem_tensorGer` with the fused
product): inside the range of the layout of `A` the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the
index `(i, j)` that goes to `idx`, outside it `A[idx]`. -/
theorem getElem_gerByEntryMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (gerByEntryMat alpha x xmap y ymap A amap ha)[idx]
      = if h : idx ∈ amap.rangeNat then
          ROps.fma
            (alpha * x[xmap (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).1.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
              (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).1.isLt))
            (y[ymap (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).2.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
              (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx h)).2.isLt))
            A[idx]
        else A[idx] := by
  split
  · rename_i hi
    have hspec : (amap.eval (amap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have ht : amap.rangeNatInv idx hi
        = (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx hi)).1.prod
            (FinHTuple.prodEquiv (.leaf I) (.leaf J) (amap.rangeNatInv idx hi)).2 :=
      ((FinHTuple.prodEquiv (.leaf I) (.leaf J)).symm_apply_apply _).symm
    rw [ht] at hspec
    exact getElem_gerByEntryMat_dest alpha x xmap y ymap A amap ha _ _ ⟨idx, hidx⟩ hspec
  · rename_i hi
    exact getElem_gerByEntryMat_other alpha x xmap y ymap A amap ha ⟨idx, hidx⟩ fun t he => hi ⟨t, he⟩

/-- **The launch over the entries is `gerGathered`** for a matrix: the same entries, in every model. -/
theorem gerByEntryMat_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerByEntryMat alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_gerByEntryMat,
    getElem_gerGathered]

/-- **The launch over the entries agrees with the launch by rows** for a matrix, entry for entry, in every
model. -/
theorem gerByEntryMat_eq_gerRowsMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerByEntryMat alpha x xmap y ymap A amap ha = gerRowsMat alpha x xmap y ymap A amap ha := by
  rw [gerByEntryMat_eq, gerRowsMat_eq]

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`gerByEntry` is `gerGathered`**: for a matrix the one launch over the entries stores what the gathers and the launch of
`gerN` store, entry by entry, in every model; for other shapes it is `gerGathered` by definition. So the theorems about
`gerGathered` (the equality with NumLean's `tensorGer` over the reals, the rounding bound) hold for `gerByEntry`. -/
theorem gerByEntry_eq {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByEntry alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha := by
  unfold gerByEntry
  split
  · exact gerByEntryMat_eq alpha x _ y _ A _ _
  · rfl

/-- **`gerByEntry` is `gerByRows`**: the launch over the entries and the launch by rows or by columns store the same
tensor. -/
theorem gerByEntry_eq_gerByRows {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByEntry alpha x xmap y ymap A amap ha = gerByRows alpha x xmap y ymap A amap ha := by
  rw [gerByEntry_eq, gerByRows_eq]

end Entry

end NumLean.KernelLang.Ops.Internal
