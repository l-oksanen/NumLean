/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Spec.TensorScatterLemmas
public import NumLean.Kernel.Ops.ScatterAdd
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Tensor.BasicLemmas

/-!
# The ordered scatter-add through NumLean's layouts as one launch: the proofs

The proofs of the theorems about `scatterAdd` (`Ops/ScatterAdd.lean`), in the namespace `Ops.Internal`;
`Ops/ScatterAddLemmas.lean` states the one to use.

* `Internal.tensorScatterAddAt_eq_fold`: the reference for one destination (`Vector.tensorScatterAddAt`) as a fold
  over the row-major positions of the normalised axes;
* `Internal.posN_dst`, `posN_src`, `ints_count`, `ints_red`: the integers of the launch;
* `Internal.toVector_scatterAdd`: **the launch is `Vector.tensorScatterAdd`**, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor ScatterAdd Axes

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-! ### The reference as a fold over the normalised axes -/

omit [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The number of positions of the normalised axes of a scatter-add is the number of indices of the shape. -/
theorem Internal.prod_axes2 {m n : Nat} (srcMap : Layout shape h(n)) (dstMap : Layout shape h(m)) :
    ((Layout.axes2 srcMap dstMap).map (·.1)).prod = shape.numel := by
  rw [Layout.axes2, Lemmas.prod_normOf, ← HTuple.Lemmas.numel_eq_prod]

omit [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- **The position of the index at the row-major position `e` in a layout of a scatter-add**, on the normalised
axes (`l = 0`: the source; `l = 1`: the destination). -/
theorem Internal.pos_axes2 {m n : Nat} (srcMap : Layout shape h(n)) (dstMap : Layout shape h(m)) (e : Nat)
    (he : e < shape.numel) :
    Layout.offZ srcMap + dot (dig ((Layout.axes2 srcMap dstMap).map (·.1)) e) (strides (Layout.axes2 srcMap dstMap) 0)
        = (((srcMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).val).toScalar : Nat) : Int) ∧
      Layout.offZ dstMap + dot (dig ((Layout.axes2 srcMap dstMap).map (·.1)) e) (strides (Layout.axes2 srcMap dstMap) 1)
        = (((dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).val).toScalar : Nat) : Int) := by
  have he' : e < shape.toList.prod := by rw [← HTuple.Lemmas.numel_eq_prod]; exact he
  have hA : e < ((Layout.axes2 srcMap dstMap).map (·.1)).prod := by rw [Internal.prod_axes2]; exact he
  rw [← Lemmas.digits_eq_dig _ _ hA]
  refine ⟨?_, ?_⟩
  · rw [← Axes.Lemmas.layout_pos_fromFin srcMap e he]
    congr 1
    exact Lemmas.dot_normOf shape.toList [Layout.strsZ srcMap, Layout.strsZ dstMap] 0 (by simp)
      (Axes.Lemmas.length_strsZ srcMap) e he'
  · rw [← Axes.Lemmas.layout_pos_fromFin dstMap e he]
    congr 1
    exact Lemmas.dot_normOf shape.toList [Layout.strsZ srcMap, Layout.strsZ dstMap] 1 (by simp)
      (Axes.Lemmas.length_strsZ dstMap) e he'

/-- **The reference for one destination as a fold over the row-major positions of the normalised axes**: the
position `e` adds the source at its source position when its destination position is `d`. -/
theorem Internal.tensorScatterAddAt_eq_fold {m n : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (d : Fin m) :
    Vector.tensorScatterAddAt src.toVector srcMap dst.toVector dstMap d
      = (List.range ((Layout.axes2 srcMap dstMap).map (·.1)).prod).foldl (fun acc e =>
          if Layout.offZ dstMap + dot (dig ((Layout.axes2 srcMap dstMap).map (·.1)) e)
              (strides (Layout.axes2 srcMap dstMap) 1) = (d.val : Int)
          then acc + (AnyBuf.ofTensor src).view.read (Layout.offZ srcMap +
            dot (dig ((Layout.axes2 srcMap dstMap).map (·.1)) e) (strides (Layout.axes2 srcMap dstMap) 0))
          else acc) dst[d] := by
  unfold Vector.tensorScatterAddAt
  rw [LawfulFold.fold_eq_foldl, Internal.prod_axes2, ← HTuple.Lemmas.entries_rowMajorIndex shape, List.foldl_map]
  have hd0 : dst.toVector[d] = dst[d] := Tensor.Lemmas.getElem_toVector dst d.1 d.2
  rw [hd0]
  refine ScatterAdd.Internal.foldl_congr' _ _ _ _ fun acc x _ => ?_
  have hlt := HTuple.Range.lt_of_mem_zero_range x.2
  have hft : IndexType.fromFin (I := FinHTuple shape) ⟨x.1.rowMajorIndex shape, (IndexType.toFin
      (⟨x.1, hlt⟩ : FinHTuple shape)).isLt⟩ = ⟨x.1, hlt⟩ := by
    have := IndexType.fromFin_toFin (I := FinHTuple shape) (⟨x.1, hlt⟩ : FinHTuple shape)
    exact this
  obtain ⟨hs, hdst⟩ := Internal.pos_axes2 srcMap dstMap (x.1.rowMajorIndex shape)
    (IndexType.toFin (⟨x.1, hlt⟩ : FinHTuple shape)).isLt
  rw [hft] at hs hdst
  rw [hs, hdst]
  have hk : ((srcMap x.1 : Nat)) < n := by
    simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem srcMap) x.1 x.2
  split_ifs with h1 h2 h2
  · congr 1
    rw [Tensor.Lemmas.getElem_toVector]
    exact (AnyBuf.Lemmas.read_ofTensor src ⟨_, hk⟩).symm
  · exact absurd (by exact_mod_cast h1) h2
  · exact absurd (by exact_mod_cast h2) h1
  · rfl

/-! ### The integers of the launch -/

omit [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
theorem Internal.length_strides_kept (A : List (Nat × List Int)) (l : Nat) :
    (strides (kept A) l).length = (scatterGrid A).dims.length := by
  simp [strides, scatterGrid, Grid.ofDims]

omit [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The destination of the work item `w`. -/
theorem Internal.posN_dst (A : List (Nat × List Int)) (sOff dOff : Int) (w : Nat) :
    Update.posN (fun j => (scatterInts A sOff dOff).getD j 0) (scatterGrid A).dims.length 0 (scatterGrid A) w
      = dOff + dot (digits ((kept A).map (·.1)) w) (strides (kept A) 1) := by
  have h := Update.Lemmas.posN_getD [] (sOff :: strides (kept A) 0 ++ [(count A : Int), redStride A]) dOff
    (strides (kept A) 1) (scatterGrid A) (Internal.length_strides_kept A 1) w
  simp only [List.nil_append, List.length_nil] at h
  exact h

omit [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The source position of the work item `w`. -/
theorem Internal.posN_src (A : List (Nat × List Int)) (sOff dOff : Int) (w : Nat) :
    Update.posN (fun j => (scatterInts A sOff dOff).getD j 0) (scatterGrid A).dims.length
        ((scatterGrid A).dims.length + 1) (scatterGrid A) w
      = sOff + dot (digits ((kept A).map (·.1)) w) (strides (kept A) 0) := by
  have h := Update.Lemmas.posN_getD (dOff :: strides (kept A) 1) [(count A : Int), redStride A] sOff
    (strides (kept A) 0) (scatterGrid A) (Internal.length_strides_kept A 0) w
  rw [List.length_cons, Internal.length_strides_kept, List.append_assoc] at h
  exact h

omit [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The number of contributions to a destination. -/
theorem Internal.ints_count (A : List (Nat × List Int)) (sOff dOff : Int) :
    (scatterInts A sOff dOff).getD (2 * (scatterGrid A).dims.length + 2) 0 = (count A : Int) := by
  have h1 := Internal.length_strides_kept A 1
  have h0 := Internal.length_strides_kept A 0
  unfold scatterInts
  rw [List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega),
    show 2 * (scatterGrid A).dims.length + 1 - (strides (kept A) 1).length = (strides (kept A) 0).length + 1 by
      omega,
    List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

omit [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The source stride of the contributions to a destination. -/
theorem Internal.ints_red (A : List (Nat × List Int)) (sOff dOff : Int) :
    (scatterInts A sOff dOff).getD (2 * (scatterGrid A).dims.length + 3) 0 = redStride A := by
  have h1 := Internal.length_strides_kept A 1
  have h0 := Internal.length_strides_kept A 0
  unfold scatterInts
  rw [List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega),
    show 2 * (scatterGrid A).dims.length + 2 - (strides (kept A) 1).length = (strides (kept A) 0).length + 1 + 1 by
      omega,
    List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
    show (strides (kept A) 0).length + 1 - (strides (kept A) 0).length = 1 by omega]
  rfl

/-! ### The launch -/

omit [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
theorem Internal.forLoop_eq_foldl {α : Type} (lo : Int) (n : Nat) (step : Int → α → α) (a : α) :
    forLoop lo n step a = (List.range n).foldl (fun acc (k : Nat) => step (lo + k) acc) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [KernelLang.Lemmas.forLoop_succ, ih, List.range_succ, List.foldl_append]; rfl

omit [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
theorem Internal.inBox_bounds {dims u : List Nat} (h : InBox dims u) :
    u.length = dims.length ∧ ∀ k (h1 : k < dims.length) (h2 : k < u.length), u[k] < dims[k] := by
  induction h with
  | nil => exact ⟨rfl, fun k h1 => by simp at h1⟩
  | cons hab _ ih =>
    refine ⟨by simp [ih.1], fun k h1 h2 => ?_⟩
    cases k with
    | zero => simpa using hab
    | succ k => simpa using ih.2 k (by simpa using h1) (by simpa using h2)

variable [KernelOps R]

/-- **The ordered scatter-add as one launch is the reference**: the `Vector` of `scatterAdd` is
`Vector.tensorScatterAdd`, in every model. -/
theorem Internal.toVector_scatterAdd {m n : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (h : ScatterAdd.ok (Layout.axes2 srcMap dstMap) = true) :
    (scatterAdd src srcMap dst dstMap h).toVector = Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap := by
  apply Vector.ext
  intro d hd
  rw [show (Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap)[d]
      = (Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap)[(⟨d, hd⟩ : Fin m)] from rfl,
    Vector.getElem_tensorScatterAdd src.toVector srcMap dst.toVector dstMap ⟨d, hd⟩,
    Internal.tensorScatterAddAt_eq_fold, Tensor.Lemmas.getElem_toVector]
  unfold scatterAdd
  refine (StoreKernel.Lemmas.getElem_runInPlace (scatterRedN (scatterGrid (Layout.axes2 srcMap dstMap)).dims.length)
    _ (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) (scatterGrid (Layout.axes2 srcMap dstMap)) .here _ _
    ⟨d, hd⟩).trans ?_
  -- names
  have hok := h
  generalize hA : Layout.axes2 srcMap dstMap = A at hok ⊢
  generalize hsO : Layout.offZ srcMap = sOff
  generalize hdO : Layout.offZ dstMap = dOff
  generalize hf : (fun j => (scatterInts A sOff dOff).getD j 0) = f
  have hred := ScatterAdd.Lemmas.red_le_of_ok hok
  have hinj := ScatterAdd.Lemmas.injCheck_of_ok hok
  have hGn : ∀ w, w < (scatterGrid A).n → w < ((kept A).map (·.1)).prod := by
    intro w hw
    simpa [scatterGrid, Grid.ofDims, Lemmas.axesSize_eq_prod] using hw
  have hpos0 : ∀ w, Update.posN f (scatterGrid A).dims.length 0 (scatterGrid A) w
      = dOff + dot (digits ((kept A).map (·.1)) w) (strides (kept A) 1) := by
    intro w; rw [← hf]; exact Internal.posN_dst A sOff dOff w
  have hpos1 : ∀ w, Update.posN f (scatterGrid A).dims.length ((scatterGrid A).dims.length + 1) (scatterGrid A) w
      = sOff + dot (digits ((kept A).map (·.1)) w) (strides (kept A) 0) := by
    intro w; rw [← hf]; exact Internal.posN_src A sOff dOff w
  have hT : f (2 * (scatterGrid A).dims.length + 2) = (count A : Int) := by rw [← hf]; exact Internal.ints_count A sOff dOff
  have hS : f (2 * (scatterGrid A).dims.length + 3) = redStride A := by rw [← hf]; exact Internal.ints_red A sOff dOff
  have hindep : (scatterRedN (scatterGrid A).dims.length).Independent (R := R)
      (Env.ints f (2 * (scatterGrid A).dims.length + 4)) ((AnyBuf.ofTensor dst).view, ((AnyBuf.ofTensor src).view, ()))
      (scatterGrid A) m := by
    refine Update.Lemmas.scatterRedN_independent _ _ _ _ _ _ ?_
    rw [← hf]
    exact ScatterAdd.Lemmas.posN_inj A hinj dOff _
  show (scatterRedN (scatterGrid A).dims.length).evalSeq (Env.ints f (2 * (scatterGrid A).dims.length + 4))
      ((AnyBuf.ofTensor dst).view, ((AnyBuf.ofTensor src).view, ())) (scatterGrid A) m (initFn dst) d = _
  have hlen : ∀ e, (dig (A.map (·.1)) e).length = A.length := fun e => by rw [Lemmas.length_dig]; simp
  have hcond : ∀ e, e < (A.map (·.1)).prod → ∀ w, w < (scatterGrid A).n →
      (dOff + dot (dig (A.map (·.1)) e) (strides A 1) = Update.posN f (scatterGrid A).dims.length 0 (scatterGrid A) w
        ↔ keptDig A (dig (A.map (·.1)) e) = dig ((kept A).map (·.1)) w) := by
    intro e he w hw
    rw [hpos0, Lemmas.digits_eq_dig _ _ (hGn w hw), ScatterAdd.Lemmas.dot_keptDig A _ (hlen e)]
    constructor
    · intro hh
      have hh' := Int.add_left_cancel hh
      refine ScatterAdd.Lemmas.dot_inj (keptAxes A) hinj _ _ ?_ ?_ ?_
      · rw [ScatterAdd.Internal.keptAxes_fst]
        exact ScatterAdd.Lemmas.inBox_keptDig A _ (ScatterAdd.Lemmas.inBox_dig _ e he)
      · rw [ScatterAdd.Internal.keptAxes_fst]
        exact ScatterAdd.Lemmas.inBox_dig _ w (hGn w hw)
      · rw [ScatterAdd.Internal.keptAxes_snd]
        exact hh'
    · intro hh
      rw [hh]
  by_cases hit : ∃ w, w < (scatterGrid A).n ∧ Update.posN f (scatterGrid A).dims.length 0 (scatterGrid A) w = (d : Int)
  · obtain ⟨w, hw, hwd⟩ := hit
    have key := StoreKernel.Lemmas.evalSeq_dest (scatterRedN (scatterGrid A).dims.length) _ _ (scatterGrid A) m
      hindep (initFn dst) (i := w) (s := 0) hw (by rw [Update.Lemmas.scatterRedN_countAt]; omega)
      (by rw [Update.Lemmas.scatterRedN_destAt, hwd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast hd⟩)
    rw [Update.Lemmas.scatterRedN_destAt, hwd, Int.toNat_natCast, Update.Lemmas.scatterRedN_valAt, hT, hS, hpos1, hwd,
      Int.toNat_natCast, Internal.forLoop_eq_foldl] at key
    refine key.trans (Eq.symm ?_)
    rw [ScatterAdd.Internal.foldl_congr' _ _ (fun acc e =>
        if keptDig A (dig (A.map (·.1)) e) = dig ((kept A).map (·.1)) w then
          acc + (fun z => (AnyBuf.ofTensor src).view.read (sOff + z)) (dot (dig (A.map (·.1)) e) (strides A 0))
        else acc) _ (fun acc e he => by
          rw [List.mem_range] at he
          have hc := hcond e he w hw
          rw [hwd] at hc
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hc.mp h1) h2
          · exact absurd (hc.mpr h2) h1
          · rfl)]
    refine (ScatterAdd.Lemmas.fold_eq A hred (fun z => (AnyBuf.ofTensor src).view.read (sOff + z)) _
      (ScatterAdd.Lemmas.inBox_dig _ w (hGn w hw)) _).trans ?_
    rw [Lemmas.digits_eq_dig _ _ (hGn w hw), ← AnyBuf.Lemmas.read_ofTensor dst ⟨d, hd⟩]
    refine ScatterAdd.Internal.foldl_congr' _ _ _ _ fun acc t _ => ?_
    show acc + (AnyBuf.ofTensor src).view.read _ = acc + (AnyBuf.ofTensor src).view.read _
    congr 2
    ring
  · simp only [not_exists, not_and] at hit
    refine (StoreKernel.Lemmas.evalSeq_untouched (scatterRedN (scatterGrid A).dims.length) _ _ (scatterGrid A) m
      (initFn dst) d (fun w s hw _ => by rw [Update.Lemmas.scatterRedN_destAt]; exact hit w hw)).trans ?_
    rw [KernelLang.Lemmas.initFn_fin dst ⟨d, hd⟩]
    symm
    refine ScatterAdd.Internal.foldl_id _ _ _ fun acc e he => ?_
    rw [List.mem_range] at he
    refine ite_eq_right_iff.mpr fun hc => ?_
    exfalso
    have hu := ScatterAdd.Lemmas.inBox_keptDig A _ (ScatterAdd.Lemmas.inBox_dig _ e he)
    obtain ⟨hl, hb⟩ := Internal.inBox_bounds hu
    have hw : flat ((kept A).map (·.1)) (keptDig A (dig (A.map (·.1)) e)) < (scatterGrid A).n := by
      have := Lemmas.flat_lt _ _ hl hb
      simpa [scatterGrid, Grid.ofDims, Lemmas.axesSize_eq_prod] using this
    apply hit _ hw
    rw [hpos0, Lemmas.digits_flat _ _ hl hb, ← ScatterAdd.Lemmas.dot_keptDig A _ (hlen e)]
    exact hc

end NumLean.KernelLang.Ops
