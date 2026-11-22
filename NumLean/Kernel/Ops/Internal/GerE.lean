module

public import NumLean.Kernel.Ops.GerE
public import NumLean.Kernel.Ops.Internal.GerRows
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas

/-!
# The rank-one update of a matrix, one work item per entry: the proofs

The theorems about `gerEL` and `gerDE` (`Ops/GerE.lean`), in the namespace `Ops.Lemmas`; `Ops/GerELemmas.lean`
lists the ones to use.

* `gerE_tdiv`, `gerE_tmod`: the work item `i J + j` is the entry of the row `i` and the column `j`;
* `getElem_gerEL_dest`, `getElem_gerEL_other`: the entry at the position of the index `(i, j)`, and an entry
  outside the layout of `A`;
* `getElem_gerEL`: every entry of the result, in every model, in the form of `getElem_gerR`;
* `gerEL_eq`: the launch is `gerR` for a matrix;
* **`gerDE_eq`**: `gerDE` is `gerR`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The row of the work item `i J + j` of a launch over the entries of a matrix with `J > j` columns: `i`. -/
theorem gerE_tdiv (i j J : Nat) (hj : j < J) : ((i * J + j : Nat) : Int).tdiv (J : Int) = (i : Int) := by
  rw [← Int.ofNat_tdiv]
  congr 1
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

/-- The column of the work item `i J + j` of a launch over the entries of a matrix with `J > j` columns: `j`. -/
theorem gerE_tmod (i j J : Nat) (hj : j < J) : ((i * J + j : Nat) : Int).tmod (J : Int) = (j : Int) := by
  rw [← Int.ofNat_tmod]
  congr 1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- **The entry of `gerEL` at the position of the index `(i, j)`**: the fused
`(alpha * x[xmap i]) * y[ymap j] + A[amap (i, j)]`. -/
theorem getElem_gerEL_dest {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (ti : FinHTuple (.leaf I)) (tj : FinHTuple (.leaf J)) (j : Fin an)
    (hj : (amap.eval (ti.prod tj).val).toScalar = j.val) :
    (gerEL alpha x xmap y ymap A amap ha)[j]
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
  have hdest : Update.gerDest (J : Int) (Layout.offZ amap) (rowStride amap) (colStride amap) (i * J + s)
      = ((j.val : Nat) : Int) := by
    unfold Update.gerDest
    rw [gerE_tdiv i s J hs, gerE_tmod i s J hs, hpos]
  unfold gerEL
  refine (StoreKernel.Lemmas.getElem_runInPlace gerS _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) ((I * J : Nat) : Grid) .here _ _ j).trans ?_
  have hd := Update.Lemmas.gerS_destAt alpha (J : Int) (Layout.offZ xmap) (leafStride xmap) (Layout.offZ ymap)
    (leafStride ymap) (Layout.offZ amap) (rowStride amap) (colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (I * J) (i * J + s) 0
  have hv := Update.Lemmas.gerS_valAt alpha (J : Int) (Layout.offZ xmap) (leafStride xmap) (Layout.offZ ymap)
    (leafStride ymap) (Layout.offZ amap) (rowStride amap) (colStride amap) (AnyBuf.ofTensor A).view
    (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (I * J) (i * J + s) 0
  rw [hdest] at hd
  rw [hdest, gerE_tdiv i s J hs, gerE_tmod i s J hs, hx, hy, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest gerS
    (alpha, ((J : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ())))
    ((I * J : Nat) : Grid) an
    (Update.Lemmas.gerS_independent alpha _ _ _ _ _ _ _ _ _ _ _ (I * J) an (gerE_dest_inj amap ha)) (initFn A)
    (i := i * J + s) (s := 0) hg (by rw [Update.Lemmas.gerS_countAt]; exact Nat.one_pos)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `gerEL` outside the layout of `A` is the entry of `A`.** -/
theorem getElem_gerEL_other {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (j : Fin an)
    (hno : ∀ t : FinHTuple (.prod (.leaf I) (.leaf J)), (amap.eval t.val).toScalar ≠ j.val) :
    (gerEL alpha x xmap y ymap A amap ha)[j] = A[j] := by
  unfold gerEL
  refine (StoreKernel.Lemmas.getElem_runInPlace gerS _
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) ((I * J : Nat) : Grid) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched gerS
    (alpha, ((J : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ())))
    ((I * J : Nat) : Grid) an (initFn A) j.val fun g s hg _ => ?_).trans (KernelLang.Lemmas.initFn_fin A j)
  have hg' : g < I * J := hg
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h => by simp [h] at hg'
  have hq : g / J < I := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  rw [Update.Lemmas.gerS_destAt]
  show Layout.offZ amap + ((g / J : Nat) : Int) * rowStride amap + ((g % J : Nat) : Int) * colStride amap ≠ _
  rw [← pos_mat]
  intro he
  exact hno ⟨.prod (.leaf (g / J)) (.leaf (g % J)), ⟨hq, Nat.mod_lt g hJ⟩⟩ (by exact_mod_cast he)

open Classical in
/-- **Every entry of `gerEL`, in the form of `getElem_gerR`** (NumLean's `getElem_tensorGer` with the fused
product): inside the range of the layout of `A` the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the
index `(i, j)` that goes to `idx`, outside it `A[idx]`. -/
theorem getElem_gerEL {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (gerEL alpha x xmap y ymap A amap ha)[idx]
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
    exact getElem_gerEL_dest alpha x xmap y ymap A amap ha _ _ ⟨idx, hidx⟩ hspec
  · rename_i hi
    exact getElem_gerEL_other alpha x xmap y ymap A amap ha ⟨idx, hidx⟩ fun t he => hi ⟨t, he⟩

/-- **The launch over the entries is `gerR`** for a matrix: the same entries, in every model. -/
theorem gerEL_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerEL alpha x xmap y ymap A amap ha = gerR alpha x xmap y ymap A amap ha := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_gerEL,
    getElem_gerR]

/-- **The launch over the entries agrees with the launch by rows** for a matrix, entry for entry, in every
model. -/
theorem gerEL_eq_gerRowsL {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerEL alpha x xmap y ymap A amap ha = gerRowsL alpha x xmap y ymap A amap ha := by
  rw [gerEL_eq, gerRowsL_eq]

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`gerDE` is `gerR`**: for a matrix the one launch over the entries stores what the gathers and the launch of
`gerK` store, entry by entry, in every model; for other shapes it is `gerR` by definition. So the theorems about
`gerR` (the equality with NumLean's `tensorGer` over the reals, the rounding bound) hold for `gerDE`. -/
theorem gerDE_eq {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerDE alpha x xmap y ymap A amap ha = gerR alpha x xmap y ymap A amap ha := by
  unfold gerDE
  split
  · exact gerEL_eq alpha x _ y _ A _ _
  · rfl

/-- **`gerDE` is `gerD`**: the launch over the entries and the launch by rows or by columns store the same
tensor. -/
theorem gerDE_eq_gerD {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerDE alpha x xmap y ymap A amap ha = gerD alpha x xmap y ymap A amap ha := by
  rw [gerDE_eq, gerD_eq]

end NumLean.KernelLang.Ops.Lemmas
