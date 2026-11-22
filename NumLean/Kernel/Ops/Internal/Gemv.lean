module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Lib.ReduceChunkLemmas
public import NumLean.Kernel.Lib.ReduceNLemmas
public import NumLean.Kernel.Lib.ReduceRealLemmas
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.Internal.Gemm
public import NumLean.Kernel.Ops.Internal.Reduce
public import NumLean.Kernel.Ops.ScatterLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.TensorLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# `tensorGemvNew` and `tensorGemv` through NumLean's layouts of any rank: the proofs

The reference forms and the proofs of the theorems of `Ops/GemvLemmas.lean`, in the namespace `Ops.Internal`.

* `gemvRowsRef A amap x xmap zero`, `gemvNewRef`, `gemvRef`: **the reference forms** of the products by lanes: `x`
  gathered, one launch of `gemvLanesN8` (a group per row) into a tensor of zeros, the scaling by `alpha` in place
  (`scalAll`), the store into `y` (`scatterOpt`); `getElem_gemvRowsRef` (every model), `gemvRowsRef_real`,
  `gemvNewRef_eq_tensorGemvNew`, `gemvRef_eq_tensorGemv` (over `ℝ`);
* `posZ_shift`, `posZ_congr`, `tree_congrD`: the position of a layout read from integers that start at an offset or
  agree on the `3 r + 1` it reads, and the halving tree depends on its `2 ^ lg` lanes only;
  `gemvNewByLanes_eq`, `gemvByLanes_eq`: **`gemvNewByLanes` and `gemvByLanes` are `gemvNewRef` and `gemvRef`** in
  every model, for any tensor of zeros (bit for bit on floats);
* `gemvNewByChunksRef A amap x xmap zero`, `gemvByChunksRef`: **the reference forms** of the products by chunks:
  the rows of `gemvRowsByChunks` for every shape; `getElem_gemvRowsByChunks`, `gemvRowsByChunks_real`,
  `gemvNewByChunksRef_eq_tensorGemvNew`, `gemvByChunksRef_eq_tensorGemv`;
* `Layout.Internal.mat_pos`, `vec_pos`, `getElem_gemvRowsMat`, `gemvRowsMat_eq`, `getElem_gemvNewMat`,
  `gemvNewMat_eq`, `getElem_run_untouched`, `gemvSetMat_eq`: the launches for a matrix are the rows by chunks;
  `gemvRowsByChunksMat_eq`, `gemvNewByChunks_eq`, `gemvByChunks_eq`: **`gemvNewByChunks` and `gemvByChunks` are
  their reference forms** with the tensor of zeros they make, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### The reference forms -/

/-- The rows of `A x`, row-major over `rows`, into `zero`: one launch, a group per row. -/
def gemvRowsRef {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  (gemvLanesN8 (Layout.dims1 amap).length).run ((cols.numel : Int), Env.ints (Layout.ints1 amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), ())) [rows.numel] zero
    (Reduce.Lemmas.gemvN_independent 8 _ _ _ _ _ rows.numel rows.numel)

/-- The fresh product `alpha * A x`, row-major over `rows`. -/
def gemvNewRef {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  scalAll alpha (gemvRowsRef A amap x xmap zero)

/-- **`y := alpha A x + beta y` through layouts of any rank**: what NumLean's `tensorGemv` takes. -/
def gemvRef {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : R^[rows.numel]) : R^[yn] :=
  scatterOpt beta (gemvNewRef alpha A amap x xmap zero) y ymap hy

/-- The fresh product `alpha * A x`, row-major over `rows`, in the order of the host: what NumLean's
`tensorGemvNew` takes. -/
def gemvNewByChunksRef {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  scalAll alpha (gemvRowsByChunks A amap x xmap zero)

/-- **`y := alpha A x + beta y` through layouts of any rank, in the order of the host**: what NumLean's
`tensorGemv` takes. -/
def gemvByChunksRef {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : R^[rows.numel]) : R^[yn] :=
  scatterOpt beta (gemvNewByChunksRef alpha A amap x xmap zero) y ymap hy

end NumLean.KernelLang.Ops

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

/-! ### By lanes -/

section Lanes

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The rows of `gemvRowsRef`, in every model**: the halving tree over the lanes of the row. -/
theorem getElem_gemvRowsRef {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) (i : Fin rows.numel) :
    (gemvRowsRef A amap x xmap zero)[i]
      = Reduce.tree 8 (fun v => Reduce.rowLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor (Layout.gather x xmap)).view
          (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
          (cols.numel : Int) (2 ^ 8) (i.val : Int) (v : Int)) 8 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (gemvLanesN 8 (Layout.dims1 amap).length) _ _ _ _ _ i.val _ i.isLt ?_
  show _ ∈ (gemvLanesN 8 (Layout.dims1 amap).length).outStores _
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor (Layout.gather x xmap)).view, ())) [rows.numel] 0
  rw [Reduce.Lemmas.outStores_gemvN]
  exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- **Over `ℝ` the row of `gemvRowsRef` is the row of the product.** -/
theorem gemvRowsRef_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ]
    {an xn : Nat} (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an)) (x : ℝ^[xn]) (xmap : Layout cols h(xn))
    (zero : ℝ^[rows.numel]) (ti : FinHTuple rows) :
    (gemvRowsRef A amap x xmap zero)[IndexType.toFin ti]
      = ∑ tk : FinHTuple cols,
          A[amap (ti.prod tk).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt amap _ (ti.prod tk).isLt) *
            x[xmap tk.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ tk.isLt) := by
  rw [getElem_gemvRowsRef, Reduce.Lemmas.tree_eq_sum]
  have h := Reduce.Lemmas.sum_rowLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor (Layout.gather x xmap)).view
    (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
    cols.numel (2 ^ 8) (by norm_num) ((IndexType.toFin ti).val : Int)
  have hL : (((2 ^ 8 : Nat)) : Int) = (2 : Int) ^ 8 := by norm_num
  rw [hL] at h
  rw [h, Finset.sum_range (fun k =>
    (AnyBuf.ofTensor A).view.read (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0
      (2 * (Layout.dims1 amap).length) (((IndexType.toFin ti).val : Int) * (cols.numel : Int) + (k : Int))) *
    (AnyBuf.ofTensor (Layout.gather x xmap)).view.read (k : Int)),
    ← FinHTuple.Lemmas.sum_fromFin cols]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (IndexType.toFin (IndexType.fromFin (I := FinHTuple cols) k)).val = k.val := by
    rw [IndexType.toFin_fromFin]
  have pa : ((IndexType.toFin ti).val : Int) * (cols.numel : Int) + (k.val : Int)
      = (((IndexType.toFin (ti.prod (IndexType.fromFin (I := FinHTuple cols) k))).val : Nat) : Int) := by
    rw [Axes.Lemmas.toFin_prod, hk]; push_cast; ring
  have hlt := (IndexType.toFin (ti.prod (IndexType.fromFin (I := FinHTuple cols) k))).isLt
  rw [pa, Axes.Lemmas.posZ_ints1 amap _ hlt]
  have hft : IndexType.fromFin (I := FinHTuple (rows.prod cols))
      ⟨(IndexType.toFin (ti.prod (IndexType.fromFin (I := FinHTuple cols) k))).val, hlt⟩
      = ti.prod (IndexType.fromFin (I := FinHTuple cols) k) := IndexType.fromFin_toFin _
  rw [hft]
  have hx : (AnyBuf.ofTensor (Layout.gather x xmap)).view.read ((k.val : Nat) : Int)
      = x[xmap (IndexType.fromFin (I := FinHTuple cols) k).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
          (IndexType.fromFin (I := FinHTuple cols) k).isLt) := by
    have h0 := Layout.Lemmas.read_gather x xmap (IndexType.fromFin (I := FinHTuple cols) k)
    simp only [IndexType.toFin_fromFin] at h0
    exact h0
  refine congrArg₂ (· * ·) ?_ hx
  exact AnyBuf.Lemmas.read_ofTensor A ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt amap _
    (ti.prod (IndexType.fromFin (I := FinHTuple cols) k)).isLt⟩

open Classical in
/-- **Over `ℝ`, `gemvRef` is NumLean's `tensorGemv`**, for layouts of any rank, `beta` given or not. -/
theorem gemvRef_eq_tensorGemv {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ]
    {an xn yn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : ℝ^[xn]) (xmap : Layout cols h(xn)) (y : ℝ^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : ℝ^[rows.numel]) :
    gemvRef alpha beta A amap x xmap y ymap hy zero
      = TensorRingOps.tensorGemv (Ks := Rs) false alpha beta A amap x xmap y ymap hy := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold gemvRef gemvNewRef
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    getElem_scatterOpt, TensorRingOps.getElem_tensorGemv]
  split
  · rename_i hi
    rw [getElem_scalAll, gemvRowsRef_real]
    cases beta with
    | none => simp [newVal, starIf]
    | some β =>
      show β * y[j.val] + _ = _ + β * y[j.val]
      rw [add_comm]
      simp [starIf]
  · rfl

/-- **Over `ℝ`, `gemvNewRef` is NumLean's `tensorGemvNew`**, for layouts of any rank and every value of the
conjugation flag. -/
theorem gemvNewRef_eq_tensorGemvNew {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {an xn : Nat} (conjA : Bool) (alpha : ℝ) (A : ℝ^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : ℝ^[xn]) (xmap : Layout cols h(xn)) (zero : ℝ^[rows.numel]) :
    gemvNewRef alpha A amap x xmap zero = TensorRingOps.tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  obtain ⟨t, rfl⟩ : ∃ t : FinHTuple rows, g = IndexType.toFin t :=
    ⟨IndexType.fromFin g, (IndexType.toFin_fromFin g).symm⟩
  unfold gemvNewRef
  rw [TensorRingOps.getElem_tensorGemvNew, getElem_scalAll, gemvRowsRef_real]
  simp [starIf]

end Lanes

section LanesD

/-- **The position from integers that start at the offset `s`** is the position from the shifted integers. -/
theorem posZ_shift (f : Nat → Int) (r s D B : Nat) (E : Int) :
    Axes.posZ f r (s + D) (s + B) E = Axes.posZ (fun j => f (s + j)) r D B E := by
  unfold Axes.posZ Axes.digitZ
  simp only [Nat.add_assoc]

/-- **The position of a layout over `r` axes reads the integers below `3 r + 1` only.** -/
theorem posZ_congr {f g : Nat → Int} (r : Nat) (h : ∀ j, j < 3 * r + 1 → f j = g j) (E : Int) :
    Axes.posZ f r 0 (2 * r) E = Axes.posZ g r 0 (2 * r) E := by
  unfold Axes.posZ Axes.digitZ
  rw [h (2 * r) (by omega)]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  have hk := k.isLt
  simp only [Nat.zero_add]
  rw [h (2 * r + 1 + k.val) (by omega), h k.val (by omega), h (r + k.val) (by omega)]

section

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The tree depends on the values of its `2 ^ lg` lanes only, level by level. -/
theorem tree_congrD_aux (lg : Nat) {f f' : Nat → R} (h : ∀ v, v < 2 ^ lg → f v = f' v) :
    ∀ (k : Nat), k ≤ lg → ∀ v, v < 2 ^ (lg - k) → Reduce.tree lg f k v = Reduce.tree lg f' k v
  | 0, _, v, hv => h v (by simpa using hv)
  | k + 1, hk, v, hv => by
    have hs : lg - (k + 1) = lg - 1 - k := by omega
    have h2 : 2 ^ (lg - k) = 2 * 2 ^ (lg - 1 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [hs] at hv
    show (if v < 2 ^ (lg - 1 - k) then Reduce.tree lg f k v + Reduce.tree lg f k (v + 2 ^ (lg - 1 - k))
        else Reduce.tree lg f k v)
      = (if v < 2 ^ (lg - 1 - k) then Reduce.tree lg f' k v + Reduce.tree lg f' k (v + 2 ^ (lg - 1 - k))
        else Reduce.tree lg f' k v)
    rw [ite_eq_left hv, ite_eq_left hv, tree_congrD_aux lg h k (by omega) v (by omega),
      tree_congrD_aux lg h k (by omega) (v + 2 ^ (lg - 1 - k)) (by omega)]

/-- **The halving tree depends on the values of its `2 ^ lg` lanes only.** -/
theorem tree_congrD (lg : Nat) {f f' : Nat → R} (h : ∀ v, v < 2 ^ lg → f v = f' v) :
    Reduce.tree lg f lg 0 = Reduce.tree lg f' lg 0 :=
  tree_congrD_aux lg h lg (Nat.le_refl _) 0 (by simp)

end

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`gemvNewByLanes` is `gemvNewRef`**, in every model, for any tensor of zeros: the same lanes, the same tree, the same
product with `alpha`. -/
theorem gemvNewByLanes_eq {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvNewByLanes alpha A amap x xmap = gemvNewRef alpha A amap x xmap zero := by
  have hrun : gemvNewByLanes alpha A amap x xmap
      = (gemvLanesAN 8 (Layout.dims1 amap).length (Layout.dims1 xmap).length).runNew
          ((cols.numel : Int), (alpha, Env.ints (gemvInts amap xmap) _))
          (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [rows.numel] rows.numel
          (Reduce.Lemmas.gemvAN_independent 8 _ _ _ _ _ _ _ rows.numel rows.numel) := by
    unfold gemvNewByLanes gemvNewByLanesWith
    exact runNew_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, gemvList_ints]; rfl) _ _ _ _ _
  rw [hrun]
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat]
  unfold gemvNewRef
  rw [← Tensor.Lemmas.getElem_fin_eq_getElem_nat (scalAll alpha _), getElem_scalAll, getElem_gemvRowsRef]
  have hst := Reduce.Lemmas.outStores_gemvAN 8 (Layout.dims1 amap).length (Layout.dims1 xmap).length
    (cols.numel : Int) alpha (gemvInts amap xmap) (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view rows.numel
  refine (Kernel.Lemmas.getElem_runNew_of_store _ _ _ _ _ _ i.val
    (alpha * Reduce.tree 8 (fun v => Reduce.rowLaneX (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view
      (Axes.posZ (gemvInts amap xmap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
      (Axes.posZ (gemvInts amap xmap) (Layout.dims1 xmap).length (3 * (Layout.dims1 amap).length + 1)
        (3 * (Layout.dims1 amap).length + 1 + 2 * (Layout.dims1 xmap).length))
      (cols.numel : Int) (2 ^ 8) (i.val : Int) (v : Int)) 8 0) i.isLt ?_).trans ?_
  · show _ ∈ (gemvLanesAN 8 (Layout.dims1 amap).length (Layout.dims1 xmap).length).outStores _
      ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ())) [rows.numel] 0
    rw [hst]
    exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩
  · refine congrArg (fun t => alpha * t) (tree_congrD 8 fun v hv => ?_)
    -- the layout of `A`: the integers below `3 ra + 1` are those of `A`
    have hA : Axes.posZ (gemvInts amap xmap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length)
        = Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length) :=
      funext fun E => posZ_congr _ (fun j hj => by unfold gemvInts; rw [ite_eq_left hj]) E
    -- the layout of `x`: the integers from `3 ra + 1` on are those of `x`
    have hX : Axes.posZ (gemvInts amap xmap) (Layout.dims1 xmap).length (3 * (Layout.dims1 amap).length + 1)
          (3 * (Layout.dims1 amap).length + 1 + 2 * (Layout.dims1 xmap).length)
        = Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) := by
      funext E
      have e1 := posZ_shift (gemvInts amap xmap) (Layout.dims1 xmap).length (3 * (Layout.dims1 amap).length + 1) 0
        (2 * (Layout.dims1 xmap).length) E
      rw [Nat.add_zero] at e1
      rw [e1]
      congr 1
      funext j
      unfold gemvInts
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [hA, hX]
    have hL : ((2 : Int) ^ 8) = (((2 ^ 8 : Nat)) : Int) := by norm_num
    rw [hL]
    refine Reduce.Lemmas.rowLaneX_eq _ _ _ _ _ cols.numel (2 ^ 8) _ v hv fun k hk => ?_
    rw [Axes.Lemmas.posZ_ints1 xmap k hk]
    refine (AnyBuf.Lemmas.read_ofTensor x ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
      (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩).isLt⟩).trans ?_
    refine Eq.trans ?_ (AnyBuf.Lemmas.read_ofTensor (Layout.gather x xmap) ⟨k, hk⟩).symm
    rw [Layout.Lemmas.getElem_gather]
    rfl

/-- **`gemvByLanes` is `gemvRef`**, in every model, for any tensor of zeros. -/
theorem gemvByLanes_eq {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : R^[rows.numel]) :
    gemvByLanes alpha beta A amap x xmap y ymap hy = gemvRef alpha beta A amap x xmap y ymap hy zero := by
  unfold gemvByLanes gemvRef
  rw [gemvNewByLanes_eq alpha A amap x xmap zero]

end LanesD

/-! ### By chunks -/

section Chunks

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The rows of `gemvRowsByChunks`, in every model**: the halving tree over the `16` lanes of the row; the lane `v`
adds the products of the columns `v, v + 16, …`, each by one fused multiply-add, from `0`. -/
theorem getElem_gemvRowsByChunks {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) (i : Fin rows.numel) :
    (gemvRowsByChunks A amap x xmap zero)[i]
      = Reduce.tree 4 (fun v => Reduce.rowLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor (Layout.gather x xmap)).view
          (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
          (cols.numel : Int) (2 ^ 4) (i.val : Int) (v : Int)) 4 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (gemvChunkN 4 (Layout.dims1 amap).length) _ _ _ _ _ i.val _ i.isLt ?_
  show _ ∈ (gemvChunkN 4 (Layout.dims1 amap).length).outStores _
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor (Layout.gather x xmap)).view, ())) [rows.numel] 0
  rw [Reduce.Lemmas.outStores_gemvChunkN]
  exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- **Over `ℝ` the row of `gemvRowsByChunks` is the row of the product.** -/
theorem gemvRowsByChunks_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ]
    {an xn : Nat} (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an)) (x : ℝ^[xn]) (xmap : Layout cols h(xn))
    (zero : ℝ^[rows.numel]) (ti : FinHTuple rows) :
    (gemvRowsByChunks A amap x xmap zero)[IndexType.toFin ti]
      = ∑ tk : FinHTuple cols,
          A[amap (ti.prod tk).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt amap _ (ti.prod tk).isLt) *
            x[xmap tk.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ tk.isLt) := by
  rw [getElem_gemvRowsByChunks, Reduce.Lemmas.tree_eq_sum]
  have h := Reduce.Lemmas.sum_rowLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor (Layout.gather x xmap)).view
    (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
    cols.numel (2 ^ 4) (by norm_num) ((IndexType.toFin ti).val : Int)
  have hL : (((2 ^ 4 : Nat)) : Int) = (2 : Int) ^ 4 := by norm_num
  rw [hL] at h
  rw [h, Finset.sum_range (fun k =>
    (AnyBuf.ofTensor A).view.read (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0
      (2 * (Layout.dims1 amap).length) (((IndexType.toFin ti).val : Int) * (cols.numel : Int) + (k : Int))) *
    (AnyBuf.ofTensor (Layout.gather x xmap)).view.read (k : Int)),
    ← FinHTuple.Lemmas.sum_fromFin cols]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (IndexType.toFin (IndexType.fromFin (I := FinHTuple cols) k)).val = k.val := by
    rw [IndexType.toFin_fromFin]
  have pa : ((IndexType.toFin ti).val : Int) * (cols.numel : Int) + (k.val : Int)
      = (((IndexType.toFin (ti.prod (IndexType.fromFin (I := FinHTuple cols) k))).val : Nat) : Int) := by
    rw [Axes.Lemmas.toFin_prod, hk]; push_cast; ring
  have hlt := (IndexType.toFin (ti.prod (IndexType.fromFin (I := FinHTuple cols) k))).isLt
  rw [pa, Axes.Lemmas.posZ_ints1 amap _ hlt]
  have hft : IndexType.fromFin (I := FinHTuple (rows.prod cols))
      ⟨(IndexType.toFin (ti.prod (IndexType.fromFin (I := FinHTuple cols) k))).val, hlt⟩
      = ti.prod (IndexType.fromFin (I := FinHTuple cols) k) := IndexType.fromFin_toFin _
  rw [hft]
  have hx : (AnyBuf.ofTensor (Layout.gather x xmap)).view.read ((k.val : Nat) : Int)
      = x[xmap (IndexType.fromFin (I := FinHTuple cols) k).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
          (IndexType.fromFin (I := FinHTuple cols) k).isLt) := by
    have h0 := Layout.Lemmas.read_gather x xmap (IndexType.fromFin (I := FinHTuple cols) k)
    simp only [IndexType.toFin_fromFin] at h0
    exact h0
  refine congrArg₂ (· * ·) ?_ hx
  exact AnyBuf.Lemmas.read_ofTensor A ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt amap _
    (ti.prod (IndexType.fromFin (I := FinHTuple cols) k)).isLt⟩

open Classical in
/-- **Over `ℝ`, `gemvByChunksRef` is NumLean's `tensorGemv`**, for layouts of any rank, `beta` given or not. -/
theorem gemvByChunksRef_eq_tensorGemv {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ]
    {an xn yn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : ℝ^[xn]) (xmap : Layout cols h(xn)) (y : ℝ^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : ℝ^[rows.numel]) :
    gemvByChunksRef alpha beta A amap x xmap y ymap hy zero
      = TensorRingOps.tensorGemv (Ks := Rs) false alpha beta A amap x xmap y ymap hy := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold gemvByChunksRef gemvNewByChunksRef
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    getElem_scatterOpt, TensorRingOps.getElem_tensorGemv]
  split
  · rename_i hi
    rw [getElem_scalAll, gemvRowsByChunks_real]
    cases beta with
    | none => simp [newVal, starIf]
    | some β =>
      show β * y[j.val] + _ = _ + β * y[j.val]
      rw [add_comm]
      simp [starIf]
  · rfl

/-- **Over `ℝ`, `gemvNewByChunksRef` is NumLean's `tensorGemvNew`**, for layouts of any rank and every value of the
conjugation flag. -/
theorem gemvNewByChunksRef_eq_tensorGemvNew {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {an xn : Nat} (conjA : Bool) (alpha : ℝ) (A : ℝ^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : ℝ^[xn]) (xmap : Layout cols h(xn)) (zero : ℝ^[rows.numel]) :
    gemvNewByChunksRef alpha A amap x xmap zero = TensorRingOps.tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  obtain ⟨t, rfl⟩ : ∃ t : FinHTuple rows, g = IndexType.toFin t :=
    ⟨IndexType.fromFin g, (IndexType.toFin_fromFin g).symm⟩
  unfold gemvNewByChunksRef
  rw [TensorRingOps.getElem_tensorGemvNew, getElem_scalAll, gemvRowsByChunks_real]
  simp [starIf]

end Chunks

end NumLean.KernelLang.Ops.Internal

/-! ### A matrix -/

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The entry of the layout of a matrix**: the index `(i, k)` is at `offset + i * matAR + k * matAC`. -/
theorem Layout.Internal.mat_pos {I K m : Nat} (l : Layout (.prod (.leaf I) (.leaf K)) h(m)) (i k : Nat) :
    (((l.eval (.prod (.leaf i) (.leaf k))).toScalar : Nat) : Int)
      = Layout.offZ l + (i : Int) * Layout.matAR l + (k : Int) * Layout.matAC l := by
  obtain ⟨⟨off, str⟩, hb⟩ := l
  cases off with | leaf o =>
  cases str with | prod sr sc =>
  cases sr with | leaf sr =>
  cases sc with | leaf sc =>
  cases sr with | leaf sr =>
  cases sc with | leaf sc =>
  show ((o + (i * sr + k * sc) : Nat) : Int) = (o : Int) + (i : Int) * (sr : Int) + (k : Int) * (sc : Int)
  push_cast
  ring

/-- **The entry of the layout of a vector**: the index `k` is at `offset + k * vecS`. -/
theorem Layout.Internal.vec_pos {K m : Nat} (l : Layout (.leaf K) h(m)) (k : Nat) :
    (((l.eval (.leaf k)).toScalar : Nat) : Int) = Layout.offZ l + (k : Int) * Layout.vecS l := by
  obtain ⟨⟨off, str⟩, hb⟩ := l
  cases off with | leaf o =>
  cases str with | leaf s =>
  cases s with | leaf s =>
  show ((o + k * s : Nat) : Int) = (o : Int) + (k : Int) * (s : Int)
  push_cast
  rfl

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The rows of `gemvRowsMat`, in every model**: the halving tree over the `16` lanes of the row
(`Reduce.matLane`); the lane `v` adds the products of the columns `v, v + 16, …`, each by one fused multiply-add,
from `0`. -/
theorem Internal.getElem_gemvRowsMat {I K an xn : Nat} (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I])
    (i : Fin I) :
    (gemvRowsMat A amap x xmap zero)[i]
      = Reduce.tree 4 (fun v => Reduce.matLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view (K : Int) (2 ^ 4)
          (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap) (Layout.vecS xmap)
          (i.val : Int) (v : Int)) 4 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (gemvMatChunk 4) _ _ _ _ _ i.val _ i.isLt ?_
  show _ ∈ (gemvMatChunk 4).outStores _ ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ())) [I] 0
  rw [Reduce.Lemmas.outStores_gemvMatChunk]
  exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- **For a matrix, `gemvRowsMat` is `gemvRowsByChunks`**: the same tensor, in every model. A lane reads the entries
that the lane of `gemvChunkN4` reads: the entry of `A` at the position of the layout, and the entry of `x` that
the gather puts at the row-major position. -/
theorem Internal.gemvRowsMat_eq {I K an xn : Nat} (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) :
    gemvRowsMat A amap x xmap zero
      = gemvRowsByChunks (rows := .leaf I) (cols := .leaf K) A amap x xmap zero := by
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Internal.getElem_gemvRowsMat]
  refine (Internal.getElem_gemvRowsByChunks (rows := .leaf I) (cols := .leaf K) A amap x xmap zero i).symm ▸ ?_
  refine congrArg (fun lane => Reduce.tree 4 lane 4 0) (funext fun v => ?_)
  have hL : (((2 ^ 4 : Nat)) : Int) = (2 : Int) ^ 4 := by norm_num
  rw [← hL]
  refine Reduce.Lemmas.matLane_eq_rowLane _ _ _ _ _ K (2 ^ 4) (by norm_num) _ _ _ _ _ _ v (fun e he => ?_)
    (fun e he => ?_)
  · -- the entry of `A`
    let ti : FinHTuple (HTuple.leaf I) := ⟨.leaf i.val, i.isLt⟩
    let tk : FinHTuple (HTuple.leaf K) := ⟨.leaf e, he⟩
    have hlt := (IndexType.toFin (ti.prod tk)).isLt
    have pa : (i.val : Int) * (K : Int) + (e : Int) = (((IndexType.toFin (ti.prod tk)).val : Nat) : Int) := by
      rw [Axes.Lemmas.toFin_prod]
      show _ = ((e + K * i.val : Nat) : Int)
      push_cast; ring
    rw [pa, Axes.Lemmas.posZ_ints1 amap _ hlt]
    have hft : IndexType.fromFin (I := FinHTuple (HTuple.prod (HTuple.leaf I) (HTuple.leaf K)))
        ⟨(IndexType.toFin (ti.prod tk)).val, hlt⟩ = ti.prod tk := IndexType.fromFin_toFin _
    rw [hft]
    exact congrArg _ (Layout.Internal.mat_pos amap i.val e).symm
  · -- the entry of `x`
    let tk : FinHTuple (HTuple.leaf K) := ⟨.leaf e, he⟩
    have h0 := Layout.Lemmas.read_gather x xmap tk
    have hk : ((IndexType.toFin tk).val : Nat) = e := rfl
    rw [hk] at h0
    rw [h0, ← Layout.Internal.vec_pos xmap e]
    exact AnyBuf.Lemmas.read_ofTensor x ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ tk.isLt⟩

/-- **The rows of `gemvNewMat`, in every model**: `alpha` times the halving tree over the `16` lanes of the row
(`Reduce.matLane`). -/
theorem Internal.getElem_gemvNewMat {I K an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I])
    (i : Fin I) :
    (gemvNewMat alpha A amap x xmap zero)[i]
      = alpha * Reduce.tree 4 (fun v => Reduce.matLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view (K : Int)
          (2 ^ 4) (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap) (Layout.vecS xmap)
          (i.val : Int) (v : Int)) 4 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (gemvMatSet 4) _ _ _ _ _ i.val _ i.isLt ?_
  show _ ∈ (gemvMatSet 4).outStores _ ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ())) [I] 0
  rw [Reduce.Lemmas.outStores_gemvMatSet]
  exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt,
    List.mem_map.mpr ⟨0, by simp, Prod.ext (by simp) rfl⟩⟩

/-- **For a matrix, `gemvNewMat` is `gemvNewByChunksRef`**: the same tensor, in every model. -/
theorem Internal.gemvNewMat_eq {I K an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) :
    gemvNewMat alpha A amap x xmap zero
      = gemvNewByChunksRef (rows := .leaf I) (cols := .leaf K) alpha A amap x xmap zero := by
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Internal.getElem_gemvNewMat]
  have h1 := Lemmas.getElem_scalAll alpha (gemvRowsByChunks (rows := .leaf I) (cols := .leaf K) A amap x xmap zero) i
  have h2 := Internal.getElem_gemvRowsMat A amap x xmap zero i
  rw [Internal.gemvRowsMat_eq] at h2
  exact (h1.trans (congrArg (alpha * ·) h2)).symm

/-- **An entry that no store of a launch names keeps its initial contents.** -/
theorem Internal.getElem_run_untouched (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) (j : Fin m)
    (hno : ∀ w ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0, w.1 ≠ (j.val : Int)) :
    (k.run params ins gdims init h)[j] = init[j] := by
  unfold Kernel.run
  rw [KernelOps.run_eq, ← Kernel.Lemmas.evalTensorAt_zero, Kernel.Lemmas.getElem_evalTensorAt,
    Stores.Lemmas.run_of_not_dest _ _ _ _ hno]
  exact KernelLang.Lemmas.initFn_fin init j

/-- **For a matrix, `gemvSetMat` is the fresh product stored through the layout of `y`**: `Ops.scatterOpt none`
of `gemvNewByChunksRef`, whatever tensor of zeros that one stores its rows into. The same tensor, in every model. -/
theorem Internal.gemvSetMat_eq {I K an xn yn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf I) h(yn)) (hy : ymap.Injective) (zero : R^[I]) :
    gemvSetMat alpha A amap x xmap y ymap hy
      = scatterOpt (shape := .leaf I) none
          (gemvNewByChunksRef (rows := .leaf I) (cols := .leaf K) alpha A amap x xmap zero) y ymap hy := by
  refine Tensor.Lemmas.ext fun j => ?_
  -- the index of the row `i` of a vector, and its position in the layout of `y`
  have hfrom : ∀ i : Fin I, (IndexType.fromFin (I := FinHTuple (HTuple.leaf I)) i).val = HTuple.leaf i.val := by
    intro i
    have h1 : IndexType.fromFin (I := FinHTuple (HTuple.leaf I))
        (IndexType.toFin (⟨.leaf i.val, i.isLt⟩ : FinHTuple (HTuple.leaf I))) = ⟨.leaf i.val, i.isLt⟩ :=
      IndexType.fromFin_toFin _
    exact congrArg FinHTuple.val h1
  have hpos : ∀ i : Fin I,
      (((ymap.eval (IndexType.fromFin (I := FinHTuple (HTuple.leaf I)) i).val).toScalar : Nat) : Int)
        = Layout.offZ ymap + (i.val : Int) * Layout.vecS ymap := by
    intro i
    rw [hfrom i]
    exact Layout.Internal.vec_pos ymap i.val
  by_cases hj : ∃ i : Fin I, Layout.offZ ymap + (i.val : Int) * Layout.vecS ymap = (j.val : Int)
  · obtain ⟨i, hi⟩ := hj
    have hd : (ymap.eval (IndexType.fromFin (I := FinHTuple (HTuple.leaf I)) i).val).toScalar = j.val := by
      have := (hpos i).trans hi
      exact_mod_cast this
    rw [Lemmas.getElem_scatterOpt_dest (shape := .leaf I) none _ y ymap hy i j hd]
    show _ = (gemvNewByChunksRef (rows := .leaf I) (cols := .leaf K) alpha A amap x xmap zero)[i]
    have hP := Internal.getElem_gemvNewMat alpha A amap x xmap zero i
    rw [Internal.gemvNewMat_eq] at hP
    refine Eq.trans ?_ hP.symm
    refine Kernel.Lemmas.getElem_run_of_store (gemvMatSet 4) _ _ _ _ _ j.val _ j.isLt ?_
    show _ ∈ (gemvMatSet 4).outStores _ ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ())) [I] 0
    rw [Reduce.Lemmas.outStores_gemvMatSet]
    exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt,
      List.mem_map.mpr ⟨0, by simp, Prod.ext hi rfl⟩⟩
  · rw [Lemmas.getElem_scatterOpt_other (shape := .leaf I) none _ y ymap hy j fun i he => hj ⟨i, by
      rw [← hpos i]; exact congrArg Nat.cast he⟩]
    refine Internal.getElem_run_untouched (gemvMatSet 4) _ _ _ y _ j fun w hw => ?_
    have hw' : w ∈ (gemvMatSet 4).outStores _ ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ())) [I] 0 :=
      hw
    rw [Reduce.Lemmas.outStores_gemvMatSet] at hw'
    obtain ⟨g, hg, hw'⟩ := List.mem_flatMap.mp hw'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw'
    exact fun he => hj ⟨⟨g, List.mem_range.mp hg⟩, he⟩

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`gemvRowsByChunksMat` is `gemvRowsByChunks`**: the same rows of `A x`, in every model, for shapes of any
rank. -/
theorem Internal.gemvRowsByChunksMat_eq {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvRowsByChunksMat A amap x xmap zero = gemvRowsByChunks A amap x xmap zero := by
  unfold gemvRowsByChunksMat
  split
  · exact Internal.gemvRowsMat_eq A _ x _ _
  · rfl

/-- **`gemvNewByChunks` is `gemvNewByChunksRef`** with the tensor of zeros it makes: the same fresh product
`alpha * A x`, in every model. -/
theorem Internal.gemvNewByChunks_eq {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) :
    gemvNewByChunks alpha A amap x xmap = gemvNewByChunksRef alpha A amap x xmap (Tensor.replicate 0) := by
  unfold gemvNewByChunks
  split
  · exact Internal.gemvNewMat_eq alpha A _ x _ _
  · rfl

/-- **`gemvByChunks` is `gemvByChunksRef`** with the tensor of zeros it makes: the same `y := alpha A x + beta y`,
in every model. -/
theorem Internal.gemvByChunks_eq {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn])
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    gemvByChunks alpha beta A amap x xmap y ymap hy
      = gemvByChunksRef alpha beta A amap x xmap y ymap hy (Tensor.replicate 0) := by
  unfold gemvByChunks
  split
  · cases beta with
    | none => exact Internal.gemvSetMat_eq alpha A _ x _ y _ _ _
    | some β =>
      exact congrArg (fun P => scatterOpt (shape := .leaf _) (some β) P y _ _) (Internal.gemvNewMat_eq alpha A _ x _ _)
  · rfl

end Ops

end NumLean.KernelLang
