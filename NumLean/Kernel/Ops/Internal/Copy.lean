module

public import NumLean.Interface.Spec.TensorTypeLemmas
public import NumLean.Kernel.Ops.Copy
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Tensor.BasicLemmas

/-!
# `copySlice` through NumLean's layouts as one launch: the proofs

The theorems about `copySliceR` (`Ops/Copy.lean`), in the namespace `Ops.Lemmas`; `Ops/CopyLemmas.lean` lists them.

* `getElem_copySliceR_dest`: the entry at the position of the work item `i` in the destination layout;
* `getElem_copySliceR_other`: an entry outside the destination layout is the entry of `dst`;
* `toVector_copySliceR`: the result is `Vector.copySlice`, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `copySliceR` at the position of the work item `i`**: the source entry of the index. -/
theorem getElem_copySliceR_dest {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) (i : Fin shape.numel) (j : Fin m)
    (hj : (dstMap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (copySliceR src srcMap dst dstMap hdst)[j]
      = (AnyBuf.ofTensor src).view.read
          (((srcMap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar : Nat) : Int) := by
  have hposY := Lemmas.axpy_posY srcMap dstMap i.val i.isLt
  rw [hj] at hposY
  unfold copySliceR
  refine (StoreKernel.Lemmas.getElem_runInPlace (copyN (axpyGrid srcMap dstMap).dims.length) _
    (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) (axpyGrid srcMap dstMap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.copyN_destAt (axpyGrid srcMap dstMap).dims.length (axpyInts srcMap dstMap)
    (AnyBuf.ofTensor dst).view (AnyBuf.ofTensor src).view (axpyGrid srcMap dstMap) i.val 0
  rw [hposY] at hd
  have key := StoreKernel.Lemmas.evalSeq_dest (copyN (axpyGrid srcMap dstMap).dims.length)
    (Env.ints (axpyInts srcMap dstMap) _) ((AnyBuf.ofTensor dst).view, ((AnyBuf.ofTensor src).view, ()))
    (axpyGrid srcMap dstMap) m
    (Update.Lemmas.copyN_independent _ _ _ _ _ m (Lemmas.axpy_posY_inj srcMap dstMap hdst)) (initFn dst)
    (i := i.val) (s := 0) i.isLt (by rw [Update.Lemmas.copyN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, Update.Lemmas.copyN_valAt, Lemmas.axpy_posX srcMap dstMap i.val i.isLt] at key
  exact key

/-- **An entry of `copySliceR` outside the destination layout is the entry of `dst`.** -/
theorem getElem_copySliceR_other {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) (j : Fin m)
    (hno : ∀ i : Fin shape.numel, (dstMap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (copySliceR src srcMap dst dstMap hdst)[j] = dst[j] := by
  unfold copySliceR
  refine (StoreKernel.Lemmas.getElem_runInPlace (copyN (axpyGrid srcMap dstMap).dims.length) _
    (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) (axpyGrid srcMap dstMap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (copyN (axpyGrid srcMap dstMap).dims.length)
    (Env.ints (axpyInts srcMap dstMap) _) ((AnyBuf.ofTensor dst).view, ((AnyBuf.ofTensor src).view, ()))
    (axpyGrid srcMap dstMap) m (initFn dst) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin dst j)
  rw [Update.Lemmas.copyN_destAt, Lemmas.axpy_posY srcMap dstMap i hi]
  intro h
  exact hno ⟨i, hi⟩ (by exact_mod_cast h)

/-- **`copySliceR` is `Vector.copySlice`**, in every model. -/
theorem toVector_copySliceR {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) :
    (copySliceR src srcMap dst dstMap hdst).toVector = Vector.copySlice src.toVector srcMap dst.toVector dstMap hdst := by
  apply Vector.ext
  intro idx hidx
  rw [Vector.getElem_copySlice, Tensor.Lemmas.getElem_toVector]
  split
  · rename_i hi
    have hspec : (dstMap.eval (dstMap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (dstMap.rangeNatInv idx hi))
        = dstMap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    rw [← hft] at hspec
    refine (getElem_copySliceR_dest src srcMap dst dstMap hdst (IndexType.toFin (dstMap.rangeNatInv idx hi))
      ⟨idx, hidx⟩ hspec).trans ?_
    rw [hft]
    have hk := (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_fin srcMap) (dstMap.rangeNatInv idx hi)
    rw [AnyBuf.Lemmas.read_ofTensor src ⟨_, hk⟩]
    simp only [HTuple.Lemmas.getElem_leaf, Tensor.Lemmas.getElem_toVector]
    rfl
  · rename_i hi
    rw [Tensor.Lemmas.getElem_toVector]
    refine getElem_copySliceR_other src srcMap dst dstMap hdst ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

end NumLean.KernelLang.Ops.Lemmas
