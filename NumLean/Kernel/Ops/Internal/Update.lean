module

public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.Internal.Axpy
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# `tensorScal`, `tensorMul` and `tensorAxpySelf` through NumLean's layouts of any rank: the proofs

The theorems about `scatterOp`, `scalR`, `mulR` and `axpySelfR` (`Ops/Update.lean`), in the namespace `Ops.Lemmas`;
`Ops/UpdateLemmas.lean` lists the ones to use.

* `getElem_scatterOp_dest`, `getElem_scatterOp_other`, `getElem_scatterOp`: every entry of `scatterOp`, in every
  model;
* `getElem_mulR_dest`, `getElem_mulR_other`, `getElem_mulR`: every entry of `mulR`, in every model, in the form of
  NumLean's `getElem_tensorMul`;
* `scalR_eq_tensorScal`, `mulR_eq_tensorMul`, `axpySelfR_eq_tensorAxpySelf`: over `ℝ` they are NumLean's.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor


variable {q : Rank} {shape : Shape q}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `scatterOp` at the position of the work item `i`.** -/
theorem getElem_scatterOp_dest {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : Fin shape.numel) (j : Fin cn)
    (hj : (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scatterOp op c P C cmap hc)[j] = op.eval c C[j] ((AnyBuf.ofTensor P).view.read (i.val : Int)) := by
  have hpos := Layout.Lemmas.posN_ints0 cmap i.val i.isLt
  rw [hj] at hpos
  unfold scatterOp
  refine (StoreKernel.Lemmas.getElem_runInPlace (scatterOpN op (Layout.grid1 cmap).dims.length) _
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.scatterOpN_destAt op (Layout.grid1 cmap).dims.length c (Layout.ints0 cmap)
    (AnyBuf.ofTensor C).view (AnyBuf.ofTensor P).view (Layout.grid1 cmap) i.val 0
  have hv := Update.Lemmas.scatterOpN_valAt op (Layout.grid1 cmap).dims.length c (Layout.ints0 cmap)
    (AnyBuf.ofTensor C).view (AnyBuf.ofTensor P).view (Layout.grid1 cmap) i.val 0
  rw [hpos] at hd
  rw [hpos, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (scatterOpN op (Layout.grid1 cmap).dims.length)
    (c, Env.ints (Layout.ints0 cmap) _) ((AnyBuf.ofTensor C).view, ((AnyBuf.ofTensor P).view, ()))
    (Layout.grid1 cmap) cn
    (Update.Lemmas.scatterOpN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc)) (initFn C)
    (i := i.val) (s := 0) i.isLt (by rw [Update.Lemmas.scatterOpN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `scatterOp` outside the destination layout is the entry of `C`.** -/
theorem getElem_scatterOp_other {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (j : Fin cn)
    (hno : ∀ i : Fin shape.numel,
      (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scatterOp op c P C cmap hc)[j] = C[j] := by
  unfold scatterOp
  refine (StoreKernel.Lemmas.getElem_runInPlace (scatterOpN op (Layout.grid1 cmap).dims.length) _
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (scatterOpN op (Layout.grid1 cmap).dims.length)
    (c, Env.ints (Layout.ints0 cmap) _) ((AnyBuf.ofTensor C).view, ((AnyBuf.ofTensor P).view, ()))
    (Layout.grid1 cmap) cn (initFn C) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin C j)
  rw [Update.Lemmas.scatterOpN_destAt, Layout.Lemmas.posN_ints0 cmap i hi]
  intro h
  exact hno ⟨i, hi⟩ (by exact_mod_cast h)

open Classical in
/-- **Every entry of `scatterOp`, in every model**: inside the range of the layout the update for the index `t`
that goes to `idx` (the operand is read at the row-major position of `t`), outside it `C[idx]`. -/
theorem getElem_scatterOp {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (scatterOp op c P C cmap hc)[idx]
      = if hi : idx ∈ cmap.rangeNat then
          op.eval c C[idx] ((AnyBuf.ofTensor P).view.read (((IndexType.toFin (cmap.rangeNatInv idx hi)).val : Nat) : Int))
        else C[idx] := by
  split
  · rename_i hi
    have hspec : (cmap.eval (cmap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (cmap.rangeNatInv idx hi))
        = cmap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    rw [← hft] at hspec
    exact getElem_scatterOp_dest op c P C cmap hc (IndexType.toFin (cmap.rangeNatInv idx hi)) ⟨idx, hidx⟩ hspec
  · rename_i hi
    refine getElem_scatterOp_other op c P C cmap hc ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

/-- **The entry of `mulR` at the position of the work item `i`.** -/
theorem getElem_mulR_dest {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < shape.numel) (j : Fin m) (k : Fin n)
    (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (mulR xs xmap ys ymap hymap)[j] = ys[j] * xs[k] := by
  unfold mulR
  refine (StoreKernel.Lemmas.getElem_runInPlace (scatterOp2N .mul (axpyGrid xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.scatterOp2N_destAt .mul (axpyGrid xmap ymap).dims.length (0 : R) (axpyInts xmap ymap) (AnyBuf.ofTensor ys).view
    (AnyBuf.ofTensor xs).view (axpyGrid xmap ymap) i 0
  have hv := Update.Lemmas.scatterOp2N_valAt .mul (axpyGrid xmap ymap).dims.length (0 : R) (axpyInts xmap ymap) (AnyBuf.ofTensor ys).view
    (AnyBuf.ofTensor xs).view (axpyGrid xmap ymap) i 0
  rw [axpy_posY xmap ymap i hi, hj] at hd
  rw [axpy_posY xmap ymap i hi, axpy_posX xmap ymap i hi, hj, hk, AnyBuf.Lemmas.read_ofTensor, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (scatterOp2N .mul (axpyGrid xmap ymap).dims.length)
    ((0 : R), Env.ints (axpyInts xmap ymap) _) ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ())) (axpyGrid xmap ymap) m
    (Update.Lemmas.scatterOp2N_independent .mul _ (0 : R) _ _ _ _ m (axpy_posY_inj xmap ymap hymap)) (initFn ys) (i := i) (s := 0) hi
    (by rw [Update.Lemmas.scatterOp2N_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `mulR` outside the destination layout is the entry of `ys`.** -/
theorem getElem_mulR_other {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (j : Fin m)
    (hno : ∀ (i : Nat) (hi : i < shape.numel),
      (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar ≠ j.val) :
    (mulR xs xmap ys ymap hymap)[j] = ys[j] := by
  unfold mulR
  refine (StoreKernel.Lemmas.getElem_runInPlace (scatterOp2N .mul (axpyGrid xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (scatterOp2N .mul (axpyGrid xmap ymap).dims.length)
    ((0 : R), Env.ints (axpyInts xmap ymap) _) ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ())) (axpyGrid xmap ymap) m
    (initFn ys) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin ys j)
  rw [Update.Lemmas.scatterOp2N_destAt, axpy_posY xmap ymap i hi]
  intro h
  exact hno i hi (by exact_mod_cast h)

open Classical in
/-- **Every entry of `mulR`, in the form of NumLean's `getElem_tensorMul`**: inside the range of the destination
layout `ys[idx] * xs[xmap t]` for the index `t` that goes to `idx`, outside it `ys[idx]`. -/
theorem getElem_mulR {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (mulR xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] * (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (ymap.rangeNatInv idx hi).isLt))
    else
      ys[idx] := by
  split
  · rename_i hi
    have hspec : (ymap.eval (ymap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    -- the work item of that index
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (ymap.rangeNatInv idx hi))
        = ymap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    have hsp' := hspec
    rw [← hft] at hsp'
    have hx : (xmap.eval (IndexType.fromFin (I := FinHTuple shape)
        (IndexType.toFin (ymap.rangeNatInv idx hi))).val).toScalar
        = (xmap.eval (ymap.rangeNatInv idx hi).val).toScalar := by rw [hft]
    exact getElem_mulR_dest xs xmap ys ymap hymap _ (IndexType.toFin (ymap.rangeNatInv idx hi)).isLt ⟨idx, hidx⟩
      ⟨(xmap.eval (ymap.rangeNatInv idx hi).val).toScalar,
        FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (ymap.rangeNatInv idx hi).isLt⟩ hsp' hx
  · rename_i hi
    refine getElem_mulR_other xs xmap ys ymap hymap ⟨idx, hidx⟩ fun i hil he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i, hil⟩, he⟩

end

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

open Classical in
/-- **Over `ℝ`, `scalR` is NumLean's `tensorScal`.** -/
theorem scalR_eq_tensorScal {n : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scalR a xs xmap hx = TensorRingOps.tensorScal (Ks := Rs) a xs xmap hx := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold scalR
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_scatterOp,
    TensorRingOps.getElem_tensorScal]
  split <;> rfl

open Classical in
/-- **Over `ℝ`, `mulR` is NumLean's `tensorMul`.** -/
theorem mulR_eq_tensorMul {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) :
    mulR xs xmap ys ymap hy = TensorRingOps.tensorMul (Ks := Rs) xs xmap ys ymap hy := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_mulR,
    TensorRingOps.getElem_tensorMul]

open Classical in
/-- **Over `ℝ`, `axpySelfR` is NumLean's `tensorAxpySelf`.** -/
theorem axpySelfR_eq_tensorAxpySelf {n : Nat} (a : ℝ) (data : ℝ^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    axpySelfR a data srcMap dstMap hd = TensorRingOps.tensorAxpySelf (Ks := Rs) a data srcMap dstMap hd h := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold axpySelfR
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_scatterOp,
    TensorRingOps.getElem_tensorAxpySelf]
  split
  · rw [Layout.Lemmas.read_gather]
    exact add_comm _ _
  · rfl

end Real

end NumLean.KernelLang.Ops.Lemmas
