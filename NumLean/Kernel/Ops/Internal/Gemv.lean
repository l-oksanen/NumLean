module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.GatherLemmas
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
# The matrix-vector product and the dot product through NumLean's layouts of any rank: the proofs

The theorems about the operations of `Ops/Gemv.lean`, in the namespace `Ops.Lemmas`; `Ops/GemvLemmas.lean` lists the
ones to use.

* `getElem_gemvRows`: **in every model**, the row `i` of `gemvRows` is the halving tree over the lanes of the row
  (`Reduce.rowLane`); `gemvRows_real`: over `ℝ` it is `∑ₖ A[amap (i, k)] * x[xmap k]`;
* `gemvR_eq_tensorGemv`: **over `ℝ`, `gemvR` is NumLean's `tensorGemv`**;
* `getElem_dotPartialsR` (every model), `dot_posX`, `dot_posY`, and `dotR_eq_tensorDot`: **over `ℝ`, `dotR` is
  NumLean's `tensorDot`** (where `star` is the identity).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor NumLean.KernelLang.Ops

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The rows of `gemvRows`, in every model**: the halving tree over the lanes of the row. -/
theorem getElem_gemvRows {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) (i : Fin rows.numel) :
    (gemvRows A amap x xmap zero)[i]
      = Reduce.tree 8 (fun v => Reduce.rowLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor (Layout.gather x xmap)).view
          (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
          (cols.numel : Int) (2 ^ 8) (i.val : Int) (v : Int)) 8 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (gemvLanesN 8 (Layout.dims1 amap).length) _ _ _ _ _ i.val _ i.isLt ?_
  show _ ∈ (gemvLanesN 8 (Layout.dims1 amap).length).outStores _
    ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor (Layout.gather x xmap)).view, ())) [rows.numel] 0
  rw [Reduce.Lemmas.outStores_gemvN]
  exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- **Over `ℝ` the row of `gemvRows` is the row of the product.** -/
theorem gemvRows_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ]
    {an xn : Nat} (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an)) (x : ℝ^[xn]) (xmap : Layout cols h(xn))
    (zero : ℝ^[rows.numel]) (ti : FinHTuple rows) :
    (gemvRows A amap x xmap zero)[IndexType.toFin ti]
      = ∑ tk : FinHTuple cols,
          A[amap (ti.prod tk).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt amap _ (ti.prod tk).isLt) *
            x[xmap tk.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ tk.isLt) := by
  rw [getElem_gemvRows, Reduce.Lemmas.tree_eq_sum]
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
/-- **Over `ℝ`, `gemvR` is NumLean's `tensorGemv`**, for layouts of any rank, `beta` given or not. -/
theorem gemvR_eq_tensorGemv {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ]
    {an xn yn : Nat} (alpha : ℝ) (beta : Option ℝ) (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : ℝ^[xn]) (xmap : Layout cols h(xn)) (y : ℝ^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : ℝ^[rows.numel]) :
    gemvR alpha beta A amap x xmap y ymap hy zero
      = TensorRingOps.tensorGemv (Ks := Rs) false alpha beta A amap x xmap y ymap hy := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold gemvR gemvNewR
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    getElem_scatterOpt, TensorRingOps.getElem_tensorGemv]
  split
  · rename_i hi
    rw [getElem_scalAll, gemvRows_real]
    cases beta with
    | none => simp [newVal, starIf]
    | some β =>
      show β * y[j.val] + _ = _ + β * y[j.val]
      rw [add_comm]
      simp [starIf]
  · rfl

/-! ### The dot product -/

section

variable {q : Rank} {shape : Shape q}

/-- The position `dotLanesN` computes in the layout of `x` for the row-major position `e`. -/
theorem dot_posX {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (e : Nat) (he : e < shape.numel) :
    Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) (e : Int)
      = (((xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Axes.Lemmas.posZ_axesInts (dotDims xmap ymap) [] (Layout.offZ ymap :: Axes.strides (dotAxes xmap ymap) 1)
    (Layout.offZ xmap) (Axes.strides (dotAxes xmap ymap) 0) (by simp [Axes.strides, dotDims]) e
  rw [List.length_nil, Nat.add_zero] at h
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 0 (by simp)
    (Axes.Lemmas.length_strsZ xmap) e (by rw [← Axes.Lemmas.numel_eq_prod]; exact he)
  exact h.trans (congrArg (Layout.offZ xmap + ·) hd)

/-- The position `dotLanesN` computes in the layout of `y` for the row-major position `e`. -/
theorem dot_posY {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (e : Nat) (he : e < shape.numel) :
    Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) (e : Int)
      = (((ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Axes.Lemmas.posZ_axesInts (dotDims xmap ymap) (Layout.offZ xmap :: Axes.strides (dotAxes xmap ymap) 0) []
    (Layout.offZ ymap) (Axes.strides (dotAxes xmap ymap) 1) (by simp [Axes.strides, dotDims]) e
  rw [List.append_nil] at h
  have el : 2 * (dotDims xmap ymap).length + (Layout.offZ xmap :: Axes.strides (dotAxes xmap ymap) 0).length
      = 3 * (dotDims xmap ymap).length + 1 := by
    simp [Axes.strides, dotDims]; omega
  rw [el] at h
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 1 (by simp)
    (Axes.Lemmas.length_strsZ ymap) e (by rw [← Axes.Lemmas.numel_eq_prod]; exact he)
  exact h.trans (congrArg (Layout.offZ ymap + ·) hd)

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the lane dot products of two layouts, in every model**: the halving tree over the lane dot
products of the group. -/
theorem getElem_dotPartialsR (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) (g : Fin G) :
    (dotPartialsR G xs xmap ys ymap zero)[g]
      = Reduce.tree 8 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
          (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (dotLanesN 8 (dotDims xmap ymap).length) _ _ _ _ _ g.val _ g.isLt ?_
  show _ ∈ (dotLanesN 8 (dotDims xmap ymap).length).outStores _
    ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) [G] 0
  rw [Reduce.Lemmas.outStores_dotN]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- **Over `ℝ`, `dotR` is NumLean's `tensorDot`**, for layouts of any shape and every number of groups (`star` is
the identity on a real scalar). -/
theorem dotR_eq_tensorDot {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ] (hstar : ∀ x : ℝ, star x = x)
    (G : Nat) (hG : 0 < G) {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m])
    (ymap : Layout shape h(m)) (zero : ℝ^[G]) (zero1 : ℝ^[1]) :
    (dotR G xs xmap ys ymap zero zero1)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap := by
  unfold dotR
  rw [Lemmas.sumPartials_one']
  simp only [getElem_dotPartialsR]
  rw [← Finset.sum_range (fun g => Reduce.tree 8 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view
      (AnyBuf.ofTensor ys).view
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
      (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g : Int) * 2 ^ 8 + (v : Int))) 8 0),
    Reduce.Lemmas.sum_groups 8 (fun p => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
      (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) p) G,
    Reduce.Lemmas.sum_laneDotF _ _ _ _ shape.numel (G * 2 ^ 8) (by positivity),
    Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) (i : Int)) *
      (AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) (i : Int)))]
  have hterm : ∀ i : Fin shape.numel,
      (AnyBuf.ofTensor xs).view.read
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) (i.val : Int)) *
        (AnyBuf.ofTensor ys).view.read
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) (i.val : Int))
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

end NumLean.KernelLang.Ops.Lemmas
