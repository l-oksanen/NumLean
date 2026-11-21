module

public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# `y := a x + y` through NumLean's layouts of any rank: the proofs

The theorems about `axpyR` (`Ops/Axpy.lean`), in the namespace `Ops.Lemmas`; `Ops/AxpyLemmas.lean` lists the ones to
use.

* `getElem_axpyR_dest`, `getElem_axpyR_other`: the entry at the position of a work item, and an entry outside the
  destination layout;
* `getElem_axpyR`: every entry of the result, in every model, in the form of NumLean's `getElem_tensorAxpy` with
  the fused product;
* `axpyR_eq_tensorAxpy`, `axpyR_eq_tensorAxpy_real`: `axpyR` is NumLean's `tensorAxpy` whenever the fused product
  is `y + a * x`, and over `ℝ`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor


variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `axpyR` at the position of the work item `i`.** -/
theorem getElem_axpyR_dest {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < shape.numel) (j : Fin m) (k : Fin n)
    (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (axpyR a xs xmap ys ymap hymap)[j] = ROps.fma a xs[k] ys[j] := by
  unfold axpyR
  refine (StoreKernel.Lemmas.getElem_runInPlace (axpyN (axpyGrid xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.axpyN_destAt (axpyGrid xmap ymap).dims.length a (axpyInts xmap ymap) (AnyBuf.ofTensor ys).view
    (AnyBuf.ofTensor xs).view (axpyGrid xmap ymap) i 0
  have hv := Update.Lemmas.axpyN_valAt (axpyGrid xmap ymap).dims.length a (axpyInts xmap ymap) (AnyBuf.ofTensor ys).view
    (AnyBuf.ofTensor xs).view (axpyGrid xmap ymap) i 0
  rw [axpy_posY xmap ymap i hi, hj] at hd
  rw [axpy_posY xmap ymap i hi, axpy_posX xmap ymap i hi, hj, hk, AnyBuf.Lemmas.read_ofTensor, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (axpyN (axpyGrid xmap ymap).dims.length)
    (a, Env.ints (axpyInts xmap ymap) _) ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ())) (axpyGrid xmap ymap) m
    (Update.Lemmas.axpyN_independent _ a _ _ _ _ m (axpy_posY_inj xmap ymap hymap)) (initFn ys) (i := i) (s := 0) hi
    (by rw [Update.Lemmas.axpyN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `axpyR` outside the destination layout is the entry of `ys`.** -/
theorem getElem_axpyR_other {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (j : Fin m)
    (hno : ∀ (i : Nat) (hi : i < shape.numel),
      (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar ≠ j.val) :
    (axpyR a xs xmap ys ymap hymap)[j] = ys[j] := by
  unfold axpyR
  refine (StoreKernel.Lemmas.getElem_runInPlace (axpyN (axpyGrid xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (axpyN (axpyGrid xmap ymap).dims.length)
    (a, Env.ints (axpyInts xmap ymap) _) ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ())) (axpyGrid xmap ymap) m
    (initFn ys) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin ys j)
  rw [Update.Lemmas.axpyN_destAt, axpy_posY xmap ymap i hi]
  intro h
  exact hno i hi (by exact_mod_cast h)

open Classical in
/-- **Every entry of `axpyR`, in the form of NumLean's `getElem_tensorAxpy`**: inside the range of the destination
layout the fused `a * xs[xmap t] + ys[idx]` for the index `t` that goes to `idx`, outside it `ys[idx]`. -/
theorem getElem_axpyR {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (axpyR a xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ROps.fma a (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (ymap.rangeNatInv idx hi).isLt)) ys[idx]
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
    exact getElem_axpyR_dest a xs xmap ys ymap hymap _ (IndexType.toFin (ymap.rangeNatInv idx hi)).isLt ⟨idx, hidx⟩
      ⟨(xmap.eval (ymap.rangeNatInv idx hi).val).toScalar,
        FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (ymap.rangeNatInv idx hi).isLt⟩ hsp' hx
  · rename_i hi
    refine getElem_axpyR_other a xs xmap ys ymap hymap ⟨idx, hidx⟩ fun i hil he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i, hil⟩, he⟩

/-- **`axpyR` is NumLean's `tensorAxpy`**, for layouts of any shape, whenever the fused product of the kernel
model is NumLean's `y + a * x` (over `ℝ`; on the floats once NumLean's update is fused too). -/
theorem axpyR_eq_tensorAxpy [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    (hfma : ∀ a x y : R, ROps.fma a x y = y + a * x)
    {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpyR a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_axpyR,
    TensorRingOps.getElem_tensorAxpy]
  split
  · rw [hfma]
  · rfl

/-- **Over `ℝ`, `axpyR` is NumLean's `tensorAxpy`**, for layouts of any shape. -/
theorem axpyR_eq_tensorAxpy_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {n m : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpyR a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap :=
  axpyR_eq_tensorAxpy (fun a x y => by show a * x + y = y + a * x; ring) a xs xmap ys ymap hymap

end NumLean.KernelLang.Ops.Lemmas
