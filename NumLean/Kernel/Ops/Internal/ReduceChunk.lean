module

public import NumLean.Kernel.Lib.ReduceChunkLemmas
public import NumLean.Kernel.Lib.ReduceRealLemmas
public import NumLean.Kernel.Ops.Internal.Gemv
public import NumLean.Kernel.Ops.Internal.Reduce
public import NumLean.Kernel.Ops.ReduceChunk
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# The reductions in the order of the host: the proofs

The theorems about the operations of `Ops/ReduceChunk.lean`, in the namespace `Ops.Lemmas`;
`Ops/ReduceChunkLemmas.lean` lists the ones to use.

* `getElem_sumC`, `getElem_dotC`, `getElem_gemvRowsC`: **in every model**, the result is the halving tree over the
  `16` lane values (`Reduce.laneSumF`, `Reduce.laneDotF`, `Reduce.rowLane` with the stride `16`);
* `sumC_eq_tensorSum`, `dotC_eq_tensorDot`, `gemvRowsC_real`, `gemvC_eq_tensorGemv`,
  `gemvNewC_eq_tensorGemvNew`: over `ℝ` the operations are NumLean's.

The positions the lanes read are those of `sumR`, `dotR`, `gemvRows`, so the lemmas about them are used as they
are (`read_pos`, `dot_posX`, `dot_posY`, `Axes.Lemmas.posZ_ints1`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor NumLean.KernelLang.Ops

section

variable {q : Rank} {shape : Shape q}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The sum in the order of the host, in every model**: the halving tree over the `16` lane sums; the lane `v`
adds the entries of the layout at the row-major positions `v, v + 16, …`, from `0`. -/
theorem getElem_sumC {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero1 : R^[1]) :
    (sumC xs xmap zero1)[(0 : Fin 1)] = Reduce.tree 4 (fun v => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
      (shape.numel : Int) (2 ^ 4) (v : Int)) 4 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (sumChunkN 4 (Layout.dims1 xmap).length) _ _ _ _ _ 0 _ (by omega) ?_
  show _ ∈ (sumChunkN 4 (Layout.dims1 xmap).length).outStores _ ((AnyBuf.ofTensor xs).view, ()) [1] 0
  rw [Reduce.Lemmas.outStores_sumChunkN]
  exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- **The dot product in the order of the host, in every model**: the halving tree over the `16` lane dot
products; the lane `v` adds the products of the entries of the two layouts at the row-major positions
`v, v + 16, …`, each by one fused multiply-add, from `0`. -/
theorem getElem_dotC {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (zero1 : R^[1]) :
    (dotC xs xmap ys ymap zero1)[(0 : Fin 1)]
      = Reduce.tree 4 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
          (shape.numel : Int) (2 ^ 4) (v : Int)) 4 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (dotChunkN 4 (dotDims xmap ymap).length) _ _ _ _ _ 0 _ (by omega) ?_
  show _ ∈ (dotChunkN 4 (dotDims xmap ymap).length).outStores _
    ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) [1] 0
  rw [Reduce.Lemmas.outStores_dotChunkN]
  exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- **Over `ℝ`, `sumC` is NumLean's `tensorSum`**, for layouts of any shape. -/
theorem sumC_eq_tensorSum {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (zero1 : ℝ^[1]) :
    (sumC xs xmap zero1)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap := by
  rw [getElem_sumC, Reduce.Lemmas.tree_eq_sum]
  have h := Reduce.Lemmas.sum_laneSumF (AnyBuf.ofTensor xs).view
    (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length)) shape.numel
    (2 ^ 4) (by norm_num)
  have hL : (((2 ^ 4 : Nat)) : Int) = (2 : Int) ^ 4 := by norm_num
  rw [hL] at h
  rw [h, Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (i : Int)))]
  rw [Finset.sum_congr rfl fun (i : Fin shape.numel) _ => read_pos xs xmap i.val i.isLt]
  rw [TensorRingOps.tensorSum_eq_sum]
  exact FinHTuple.Lemmas.sum_fromFin shape
    (fun t => xs[xmap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ t.isLt))

/-- **Over `ℝ`, `dotC` is NumLean's `tensorDot`**, for layouts of any shape (`star` is the identity on a real
scalar). -/
theorem dotC_eq_tensorDot {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ] (hstar : ∀ x : ℝ, star x = x)
    {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m)) (zero1 : ℝ^[1]) :
    (dotC xs xmap ys ymap zero1)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap := by
  rw [getElem_dotC, Reduce.Lemmas.tree_eq_sum]
  have h := Reduce.Lemmas.sum_laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
    (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
    (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1)) shape.numel
    (2 ^ 4) (by norm_num)
  have hL : (((2 ^ 4 : Nat)) : Int) = (2 : Int) ^ 4 := by norm_num
  rw [hL] at h
  rw [h, Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) (i : Int)) *
      (AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) (i : Int)))]
  have hterm : ∀ i : Fin shape.numel,
      (AnyBuf.ofTensor xs).view.read
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) (i.val : Int)) *
        (AnyBuf.ofTensor ys).view.read
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1)
            (i.val : Int))
      = xs[xmap (IndexType.fromFin (I := FinHTuple shape) i).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
            (IndexType.fromFin (I := FinHTuple shape) i).isLt) *
          ys[ymap (IndexType.fromFin (I := FinHTuple shape) i).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
            (IndexType.fromFin (I := FinHTuple shape) i).isLt) := by
    intro i
    rw [dot_posX xmap ymap i.val i.isLt, dot_posY xmap ymap i.val i.isLt]
    exact congrArg₂ (· * ·)
      (AnyBuf.Lemmas.read_ofTensor xs ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (IndexType.fromFin (I := FinHTuple shape) i).isLt⟩)
      (AnyBuf.Lemmas.read_ofTensor ys ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
        (IndexType.fromFin (I := FinHTuple shape) i).isLt⟩)
  rw [Finset.sum_congr rfl fun i _ => hterm i, TensorRingOps.tensorDot_eq_sum]
  simp only [hstar]
  exact FinHTuple.Lemmas.sum_fromFin shape (fun t =>
    xs[xmap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ t.isLt) *
      ys[ymap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ t.isLt))

end

/-! ### The matrix-vector product -/

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The rows of `gemvRowsC`, in every model**: the halving tree over the `16` lanes of the row; the lane `v`
adds the products of the columns `v, v + 16, …`, each by one fused multiply-add, from `0`. -/
theorem getElem_gemvRowsC {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) (i : Fin rows.numel) :
    (gemvRowsC A amap x xmap zero)[i]
      = Reduce.tree 4 (fun v => Reduce.rowLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor (Layout.gather x xmap)).view
          (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
          (cols.numel : Int) (2 ^ 4) (i.val : Int) (v : Int)) 4 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (gemvChunkN 4 (Layout.dims1 amap).length) _ _ _ _ _ i.val _ i.isLt ?_
  show _ ∈ (gemvChunkN 4 (Layout.dims1 amap).length).outStores _
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor (Layout.gather x xmap)).view, ())) [rows.numel] 0
  rw [Reduce.Lemmas.outStores_gemvChunkN]
  exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- **Over `ℝ` the row of `gemvRowsC` is the row of the product.** -/
theorem gemvRowsC_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ]
    {an xn : Nat} (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an)) (x : ℝ^[xn]) (xmap : Layout cols h(xn))
    (zero : ℝ^[rows.numel]) (ti : FinHTuple rows) :
    (gemvRowsC A amap x xmap zero)[IndexType.toFin ti]
      = ∑ tk : FinHTuple cols,
          A[amap (ti.prod tk).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt amap _ (ti.prod tk).isLt) *
            x[xmap tk.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ tk.isLt) := by
  rw [getElem_gemvRowsC, Reduce.Lemmas.tree_eq_sum]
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
/-- **Over `ℝ`, `gemvC` is NumLean's `tensorGemv`**, for layouts of any rank, `beta` given or not. -/
theorem gemvC_eq_tensorGemv {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ]
    {an xn yn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : ℝ^[xn]) (xmap : Layout cols h(xn)) (y : ℝ^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : ℝ^[rows.numel]) :
    gemvC alpha beta A amap x xmap y ymap hy zero
      = TensorRingOps.tensorGemv (Ks := Rs) false alpha beta A amap x xmap y ymap hy := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold gemvC gemvNewC
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    getElem_scatterOpt, TensorRingOps.getElem_tensorGemv]
  split
  · rename_i hi
    rw [getElem_scalAll, gemvRowsC_real]
    cases beta with
    | none => simp [newVal, starIf]
    | some β =>
      show β * y[j.val] + _ = _ + β * y[j.val]
      rw [add_comm]
      simp [starIf]
  · rfl

/-- **Over `ℝ`, `gemvNewC` is NumLean's `tensorGemvNew`**, for layouts of any rank and every value of the
conjugation flag. -/
theorem gemvNewC_eq_tensorGemvNew {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {an xn : Nat} (conjA : Bool) (alpha : ℝ) (A : ℝ^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : ℝ^[xn]) (xmap : Layout cols h(xn)) (zero : ℝ^[rows.numel]) :
    gemvNewC alpha A amap x xmap zero = TensorRingOps.tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  obtain ⟨t, rfl⟩ : ∃ t : FinHTuple rows, g = IndexType.toFin t :=
    ⟨IndexType.fromFin g, (IndexType.toFin_fromFin g).symm⟩
  unfold gemvNewC
  rw [TensorRingOps.getElem_tensorGemvNew, getElem_scalAll, gemvRowsC_real]
  simp [starIf]

end NumLean.KernelLang.Ops.Lemmas
