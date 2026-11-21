module

public import NumLean.Kernel.Ops.GerRows
public import NumLean.Kernel.Ops.Internal.Ger
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelPLemmas
public import NumLean.Kernel.Run.StoreKernelP.RunLemmas

/-!
# The rank-one update of a matrix by rows or by columns: the proofs

The theorems about `gerRowsL`, `gerColsL`, `gerMat` and `gerD` (`Ops/GerRows.lean`), in the namespace
`Ops.Lemmas`; `Ops/GerRowsLemmas.lean` lists the ones to use.

* `pos_leaf`: the entry of an index in a layout of one axis is the offset plus the stride;
* `getElem_gerRowsL_dest`, `getElem_gerRowsL_other`, `getElem_gerColsL_dest`, `getElem_gerColsL_other`: the entry
  at the position of the index `(i, j)`, and an entry outside the layout of `A`;
* `getElem_gerRowsL`, `getElem_gerColsL`: every entry of the result, in every model, in the form of
  `getElem_gerR`;
* `gerRowsL_eq`, `gerColsL_eq`, `gerMat_eq`: each launch is `gerR` for a matrix;
* **`gerD_eq`**: `gerD` is `gerR`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The entry of the index `i` in a layout of one axis: the offset plus the stride. -/
theorem pos_leaf {e n : Nat} (l : Layout (.leaf e) h(n)) (i : Nat) :
    (((l.eval (.leaf i)).toScalar : Nat) : Int) = Layout.offZ l + (i : Int) * leafStride l := by
  obtain ⟨⟨o, s⟩, hb⟩ := l
  cases o with | leaf o =>
  cases s with | leaf s =>
  cases s with | leaf s =>
  simp [FinHTupleMap.eval, HTupleMap.eval, HTuple.dot, HTuple.dotWith, Layout.offZ, leafStride, HTuple.toScalar]

/-- **The entry of `gerRowsL` at the position of the index `(i, j)`**: the fused
`(alpha * x[xmap i]) * y[ymap j] + A[amap (i, j)]`. -/
theorem getElem_gerRowsL_dest {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (ti : FinHTuple (.leaf I)) (tj : FinHTuple (.leaf J)) (j : Fin an)
    (hj : (amap.eval (ti.prod tj).val).toScalar = j.val) :
    (gerRowsL alpha x xmap y ymap A amap ha)[j]
      = ROps.fma (alpha * x[xmap ti.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ ti.isLt))
          (y[ymap tj.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ tj.isLt)) A[j] := by
  obtain ⟨vi, hvi⟩ := ti
  obtain ⟨vj, hvj⟩ := tj
  cases vi with | leaf i =>
  cases vj with | leaf s =>
  have hi : i < I := hvi
  have hs : s < J := hvj
  have hpos : Layout.offZ amap + (i : Int) * rowStride amap + (s : Int) * colStride amap = ((j.val : Nat) : Int) := by
    rw [← pos_mat]
    exact congrArg (fun k : Nat => (k : Int)) hj
  have hx : (AnyBuf.ofTensor x).view.read (Layout.offZ xmap + (i : Int) * leafStride xmap)
      = x[xmap (.leaf i)]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi) := by
    rw [← pos_leaf]
    exact AnyBuf.Lemmas.read_ofTensor x ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi⟩
  have hy : (AnyBuf.ofTensor y).view.read (Layout.offZ ymap + (s : Int) * leafStride ymap)
      = y[ymap (.leaf s)]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj) := by
    rw [← pos_leaf]
    exact AnyBuf.Lemmas.read_ofTensor y ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj⟩
  unfold gerRowsL
  refine (StoreKernelP.Lemmas.getElem_runInPlace gerRows _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (I : Grid) .here _ _ j).trans ?_
  have hd := Update.Lemmas.gerRows_destAt alpha (J : Int) (Layout.offZ xmap) (leafStride xmap) (Layout.offZ ymap)
    (leafStride ymap) (Layout.offZ amap) (rowStride amap) (colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (I : Grid) i s
  have hv := Update.Lemmas.gerRows_valAt alpha (J : Int) (Layout.offZ xmap) (leafStride xmap) (Layout.offZ ymap)
    (leafStride ymap) (Layout.offZ amap) (rowStride amap) (colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (I : Grid) i s
  rw [hpos] at hd
  rw [hpos, hx, hy, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernelP.Lemmas.evalSeq_dest gerRows
    (alpha, ((J : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ()))) (I : Grid) an
    (Update.Lemmas.gerRows_independent alpha J _ _ _ _ _ _ _ _ _ _ _ an (gerRows_dest_inj amap ha)) (initFn A)
    (i := i) (s := s) hi (by rw [Update.Lemmas.gerRows_countAt]; exact hs)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `gerRowsL` outside the layout of `A` is the entry of `A`.** -/
theorem getElem_gerRowsL_other {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (j : Fin an)
    (hno : ∀ t : FinHTuple (.prod (.leaf I) (.leaf J)), (amap.eval t.val).toScalar ≠ j.val) :
    (gerRowsL alpha x xmap y ymap A amap ha)[j] = A[j] := by
  unfold gerRowsL
  refine (StoreKernelP.Lemmas.getElem_runInPlace gerRows _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (I : Grid) .here _ _ j).trans ?_
  refine (StoreKernelP.Lemmas.evalSeq_untouched gerRows
    (alpha, ((J : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ()))) (I : Grid) an
    (initFn A) j.val fun i s hi hs => ?_).trans (KernelLang.Lemmas.initFn_fin A j)
  rw [Update.Lemmas.gerRows_countAt] at hs
  rw [Update.Lemmas.gerRows_destAt, ← pos_mat]
  intro he
  exact hno ⟨.prod (.leaf i) (.leaf s), ⟨hi, hs⟩⟩ (by exact_mod_cast he)

open Classical in
/-- **Every entry of `gerRowsL`, in the form of `getElem_gerR`** (NumLean's `getElem_tensorGer` with the fused
product): inside the range of the layout of `A` the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the
index `(i, j)` that goes to `idx`, outside it `A[idx]`. -/
theorem getElem_gerRowsL {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (gerRowsL alpha x xmap y ymap A amap ha)[idx]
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
    exact getElem_gerRowsL_dest alpha x xmap y ymap A amap ha _ _ ⟨idx, hidx⟩ hspec
  · rename_i hi
    exact getElem_gerRowsL_other alpha x xmap y ymap A amap ha ⟨idx, hidx⟩ fun t he => hi ⟨t, he⟩

/-- **The entry of `gerColsL` at the position of the index `(i, j)`**: the fused
`(alpha * x[xmap i]) * y[ymap j] + A[amap (i, j)]`. -/
theorem getElem_gerColsL_dest {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (ti : FinHTuple (.leaf I)) (tj : FinHTuple (.leaf J)) (j : Fin an)
    (hj : (amap.eval (ti.prod tj).val).toScalar = j.val) :
    (gerColsL alpha x xmap y ymap A amap ha)[j]
      = ROps.fma (alpha * x[xmap ti.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ ti.isLt))
          (y[ymap tj.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ tj.isLt)) A[j] := by
  obtain ⟨vi, hvi⟩ := ti
  obtain ⟨vj, hvj⟩ := tj
  cases vi with | leaf i =>
  cases vj with | leaf s =>
  have hi : i < I := hvi
  have hs : s < J := hvj
  have hpos : Layout.offZ amap + (i : Int) * rowStride amap + (s : Int) * colStride amap = ((j.val : Nat) : Int) := by
    rw [← pos_mat]
    exact congrArg (fun k : Nat => (k : Int)) hj
  have hx : (AnyBuf.ofTensor x).view.read (Layout.offZ xmap + (i : Int) * leafStride xmap)
      = x[xmap (.leaf i)]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi) := by
    rw [← pos_leaf]
    exact AnyBuf.Lemmas.read_ofTensor x ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ hvi⟩
  have hy : (AnyBuf.ofTensor y).view.read (Layout.offZ ymap + (s : Int) * leafStride ymap)
      = y[ymap (.leaf s)]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj) := by
    rw [← pos_leaf]
    exact AnyBuf.Lemmas.read_ofTensor y ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ hvj⟩
  unfold gerColsL
  refine (StoreKernelP.Lemmas.getElem_runInPlace gerCols _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (J : Grid) .here _ _ j).trans ?_
  have hd := Update.Lemmas.gerCols_destAt alpha (I : Int) (Layout.offZ xmap) (leafStride xmap) (Layout.offZ ymap)
    (leafStride ymap) (Layout.offZ amap) (rowStride amap) (colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (J : Grid) s i
  have hv := Update.Lemmas.gerCols_valAt alpha (I : Int) (Layout.offZ xmap) (leafStride xmap) (Layout.offZ ymap)
    (leafStride ymap) (Layout.offZ amap) (rowStride amap) (colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (J : Grid) s i
  rw [hpos] at hd
  rw [hpos, hx, hy, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernelP.Lemmas.evalSeq_dest gerCols
    (alpha, ((I : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ()))) (J : Grid) an
    (Update.Lemmas.gerCols_independent alpha I _ _ _ _ _ _ _ _ _ _ _ an (gerCols_dest_inj amap ha)) (initFn A)
    (i := s) (s := i) hs (by rw [Update.Lemmas.gerCols_countAt]; exact hi)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `gerColsL` outside the layout of `A` is the entry of `A`.** -/
theorem getElem_gerColsL_other {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (j : Fin an)
    (hno : ∀ t : FinHTuple (.prod (.leaf I) (.leaf J)), (amap.eval t.val).toScalar ≠ j.val) :
    (gerColsL alpha x xmap y ymap A amap ha)[j] = A[j] := by
  unfold gerColsL
  refine (StoreKernelP.Lemmas.getElem_runInPlace gerCols _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (J : Grid) .here _ _ j).trans ?_
  refine (StoreKernelP.Lemmas.evalSeq_untouched gerCols
    (alpha, ((I : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ()))) (J : Grid) an
    (initFn A) j.val fun i s hi hs => ?_).trans (KernelLang.Lemmas.initFn_fin A j)
  rw [Update.Lemmas.gerCols_countAt] at hs
  rw [Update.Lemmas.gerCols_destAt, ← pos_mat]
  intro he
  exact hno ⟨.prod (.leaf s) (.leaf i), ⟨hs, hi⟩⟩ (by exact_mod_cast he)

open Classical in
/-- **Every entry of `gerColsL`, in the form of `getElem_gerR`** (NumLean's `getElem_tensorGer` with the fused
product): inside the range of the layout of `A` the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the
index `(i, j)` that goes to `idx`, outside it `A[idx]`. -/
theorem getElem_gerColsL {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (gerColsL alpha x xmap y ymap A amap ha)[idx]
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
    exact getElem_gerColsL_dest alpha x xmap y ymap A amap ha _ _ ⟨idx, hidx⟩ hspec
  · rename_i hi
    exact getElem_gerColsL_other alpha x xmap y ymap A amap ha ⟨idx, hidx⟩ fun t he => hi ⟨t, he⟩

/-- **The launch by rows is `gerR`** for a matrix: the same entries, in every model. -/
theorem gerRowsL_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerRowsL alpha x xmap y ymap A amap ha = gerR alpha x xmap y ymap A amap ha := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_gerRowsL,
    getElem_gerR]

/-- **The launch by columns is `gerR`** for a matrix: the same entries, in every model. -/
theorem gerColsL_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerColsL alpha x xmap y ymap A amap ha = gerR alpha x xmap y ymap A amap ha := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_gerColsL,
    getElem_gerR]

/-- **The launch of a matrix, by rows or by columns, is `gerR`.** -/
theorem gerMat_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerMat alpha x xmap y ymap A amap ha = gerR alpha x xmap y ymap A amap ha := by
  unfold gerMat
  split
  · exact gerRowsL_eq alpha x xmap y ymap A amap ha
  · exact gerColsL_eq alpha x xmap y ymap A amap ha

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`gerD` is `gerR`**: for a matrix the one launch stores what the gathers and the launch of `gerK` store,
entry by entry, in every model; for other shapes it is `gerR` by definition. So the theorems about `gerR` (the
equality with NumLean's `tensorGer` over the reals, the rounding bound) hold for `gerD`. -/
theorem gerD_eq {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerD alpha x xmap y ymap A amap ha = gerR alpha x xmap y ymap A amap ha := by
  unfold gerD
  split
  · exact gerMat_eq alpha x _ y _ A _ _
  · rfl

end NumLean.KernelLang.Ops.Lemmas
