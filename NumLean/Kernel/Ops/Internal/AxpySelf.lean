module

public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Ops.AxpySelf
public import NumLean.Kernel.Ops.Internal.Update
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas

/-!
# `tensorAxpySelf` as one launch in place: the proofs

The theorems about `axpySelfD` (`Ops/AxpySelf.lean`), in the namespace `Ops.Lemmas`; `Ops/AxpySelfLemmas.lean`
lists the ones to use.

* `getElem_axpySelfD_dest`, `getElem_axpySelfD_other`: the entry at the destination position of a work item, and
  an entry outside the destination layout;
* `getElem_axpySelfD`: every entry of the result, in every model, in the form of NumLean's
  `getElem_tensorAxpySelf` with the fused product;
* `getElem_axpySelfR`: every entry of `axpySelfR` (the gather and the launch), in the same form;
* **`axpySelfD_eq`**: `axpySelfD` is `axpySelfR`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `axpySelfD` at the destination position of the work item `i`**: the fused
`a * data[src] + data[dst]`, both read in the tensor before the update. -/
theorem getElem_axpySelfD_dest {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (i : Nat) (hi : i < shape.numel)
    (j k : Fin n) (hj : (dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (srcMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (axpySelfD a data srcMap dstMap hd h)[j] = ROps.fma a data[k] data[j] := by
  unfold axpySelfD
  refine (StoreKernel.Lemmas.getElem_runInPlace (axpySelfN (axpyGrid srcMap dstMap).dims.length) _
    (AnyBuf.ofTensor data, ()) (axpyGrid srcMap dstMap) .here _ _ j).trans ?_
  have hdst := Update.Lemmas.axpySelfN_destAt (axpyGrid srcMap dstMap).dims.length a (axpyInts srcMap dstMap)
    (AnyBuf.ofTensor data).view (axpyGrid srcMap dstMap) i 0
  have hv := Update.Lemmas.axpySelfN_valAt (axpyGrid srcMap dstMap).dims.length a (axpyInts srcMap dstMap)
    (AnyBuf.ofTensor data).view (axpyGrid srcMap dstMap) i 0
  rw [axpy_posY srcMap dstMap i hi, hj] at hdst
  rw [axpy_posY srcMap dstMap i hi, axpy_posX srcMap dstMap i hi, hj, hk, AnyBuf.Lemmas.read_ofTensor,
    AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (axpySelfN (axpyGrid srcMap dstMap).dims.length)
    (a, Env.ints (axpyInts srcMap dstMap) _) ((AnyBuf.ofTensor data).view, ()) (axpyGrid srcMap dstMap) n
    (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (axpy_posY_inj srcMap dstMap hd)) (initFn data) (i := i)
    (s := 0) hi (by rw [Update.Lemmas.axpySelfN_countAt]; omega)
    (by rw [hdst]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hdst, hv] at key
  exact key

/-- **An entry of `axpySelfD` outside the destination layout is the entry of `data`.** -/
theorem getElem_axpySelfD_other {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (j : Fin n)
    (hno : ∀ (i : Nat) (hi : i < shape.numel),
      (dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar ≠ j.val) :
    (axpySelfD a data srcMap dstMap hd h)[j] = data[j] := by
  unfold axpySelfD
  refine (StoreKernel.Lemmas.getElem_runInPlace (axpySelfN (axpyGrid srcMap dstMap).dims.length) _
    (AnyBuf.ofTensor data, ()) (axpyGrid srcMap dstMap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (axpySelfN (axpyGrid srcMap dstMap).dims.length)
    (a, Env.ints (axpyInts srcMap dstMap) _) ((AnyBuf.ofTensor data).view, ()) (axpyGrid srcMap dstMap) n
    (initFn data) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin data j)
  rw [Update.Lemmas.axpySelfN_destAt, axpy_posY srcMap dstMap i hi]
  intro he
  exact hno i hi (by exact_mod_cast he)

open Classical in
/-- **Every entry of `axpySelfD`, in the form of NumLean's `getElem_tensorAxpySelf`**: inside the range of the
destination layout the fused `a * data[srcMap t] + data[idx]` for the index `t` that goes to `idx`, outside it
`data[idx]`. -/
theorem getElem_axpySelfD {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (idx : Nat) (hidx : idx < n) :
    (axpySelfD a data srcMap dstMap hd h)[idx]
    =
    if hi : idx ∈ dstMap.rangeNat then
      ROps.fma a (data[srcMap (dstMap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt srcMap _
        (dstMap.rangeNatInv idx hi).isLt)) data[idx]
    else
      data[idx] := by
  split
  · rename_i hi
    have hspec : (dstMap.eval (dstMap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (dstMap.rangeNatInv idx hi))
        = dstMap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    have hsp' := hspec
    rw [← hft] at hsp'
    have hx : (srcMap.eval (IndexType.fromFin (I := FinHTuple shape)
        (IndexType.toFin (dstMap.rangeNatInv idx hi))).val).toScalar
        = (srcMap.eval (dstMap.rangeNatInv idx hi).val).toScalar := by rw [hft]
    exact getElem_axpySelfD_dest a data srcMap dstMap hd h _ (IndexType.toFin (dstMap.rangeNatInv idx hi)).isLt
      ⟨idx, hidx⟩ ⟨(srcMap.eval (dstMap.rangeNatInv idx hi).val).toScalar,
        FinHTupleMap.Lemmas.eval_toScalar_lt srcMap _ (dstMap.rangeNatInv idx hi).isLt⟩ hsp' hx
  · rename_i hi
    refine getElem_axpySelfD_other a data srcMap dstMap hd h ⟨idx, hidx⟩ fun i hil he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i, hil⟩, he⟩

open Classical in
/-- **Every entry of `axpySelfR`, in the form of NumLean's `getElem_tensorAxpySelf`**: the same expression as
`getElem_axpySelfD`. -/
theorem getElem_axpySelfR {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (idx : Nat) (hidx : idx < n) :
    (axpySelfR a data srcMap dstMap hd)[idx]
    =
    if hi : idx ∈ dstMap.rangeNat then
      ROps.fma a (data[srcMap (dstMap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt srcMap _
        (dstMap.rangeNatInv idx hi).isLt)) data[idx]
    else
      data[idx] := by
  unfold axpySelfR
  rw [getElem_scatterOp]
  split
  · rw [Layout.Lemmas.read_gather]
    rfl
  · rfl

/-- **`axpySelfD` is `axpySelfR`**: the launch in place stores what the gather and the launch store, entry by
entry, in every model. So the theorems about `axpySelfR` (the equality with NumLean's `tensorAxpySelf` over the
reals, the rounding bound) hold for `axpySelfD`. -/
theorem axpySelfD_eq {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) :
    axpySelfD a data srcMap dstMap hd h = axpySelfR a data srcMap dstMap hd := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_axpySelfD,
    getElem_axpySelfR]

end NumLean.KernelLang.Ops.Lemmas
