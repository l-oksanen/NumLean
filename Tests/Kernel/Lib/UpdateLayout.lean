/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Lib.UpdateTheorems
public import Tests.Kernel.Lib.Examples.Update

/-!
# The update `y := a x + y` through NumLean's layouts

`axpyL a xs xmap ys ymap hymap`: `axpyS` in place for two flat layouts (`Layout h(len) h(n)`: an offset and a
stride), with the injectivity of the destination layout, which is what NumLean's `tensorAxpy` takes.

* `eval_leaf`: a flat layout is `offset + i * stride`; `layout_inj`: an injective one sends different work items
  to different positions, so the launch is independent and may store into what it reads;
* `getElem_axpyL`: **every entry of the result, in every model, in the form of NumLean's `getElem_tensorAxpy`**:
  inside the range of the destination layout `fma a xs[xmap t] ys[idx]` for the index `t` that goes to `idx`,
  outside it `ys[idx]`;
* `axpyL_eq_tensorAxpy`: **`axpyL` is NumLean's `tensorAxpy`** whenever the fused product is `y + a * x`;
  `axpyL_eq_tensorAxpy_real`: over `ℝ`.

The library's `Ops.axpy` (`Kernel/Ops/Update.lean`) is this operation for layouts of any rank. The proof of
`StoreKernel.InPlace` is `Update.Lemmas.axpyS_inPlace`, which takes no injectivity.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Update

open NumLean.KernelLang NumLean NumLean.Tensor
open NumLean.Tests.KernelLang.Examples

/-- The offset of a flat layout. -/
def loff {len m : Nat} (f : Layout h(len) h(m)) : Nat := f.offset.toScalar

/-- The stride of a flat layout. -/
def lstr {len m : Nat} (f : Layout h(len) h(m)) : Nat := f.stride.toScalar.toScalar

/-- **A flat layout is an offset and a stride.** -/
theorem eval_leaf {len m : Nat} (f : Layout h(len) h(m)) (i : HTuple Nat .leaf) :
    (f.eval i).toScalar = loff f + i.toScalar * lstr f := by
  obtain ⟨⟨off, str⟩, hb⟩ := f
  cases off with | leaf o =>
  cases str with | leaf s =>
  cases s with | leaf s =>
  cases i with | leaf i =>
  rfl

/-- An injective flat layout sends different work items to different positions. -/
theorem layout_inj {len m : Nat} (f : Layout h(len) h(m)) (hf : f.Injective) :
    ∀ i i' : Nat, i < len → i' < len →
      ((loff f : Nat) : Int) + (i : Int) * ((lstr f : Nat) : Int) = (loff f : Int) + (i' : Int) * (lstr f : Int) →
      i = i' := by
  intro i i' hi hi' he
  have hn : loff f + i * lstr f = loff f + i' * lstr f := by exact_mod_cast he
  have key : f.evalFin (FinHTuple.ofNatLt i hi) = f.evalFin (FinHTuple.ofNatLt i' hi') := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    rw [eval_leaf, eval_leaf]
    exact hn
  have := congrArg (fun t : FinHTuple h(len) => t.val.toScalar) (hf key)
  exact this

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`y := a x + y` through two flat layouts**, in place: what NumLean's `tensorAxpy` takes. -/
def axpyL {len n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout h(len) h(n)) (ys : R^[m]) (ymap : Layout h(len) h(m))
    (hymap : ymap.Injective) : R^[m] :=
  axpyS.runInPlace (a, ((loff xmap : Int), ((lstr xmap : Int), ((loff ymap : Int), ((lstr ymap : Int), ())))))
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (len : Grid) .here
    (Update.Lemmas.axpyS_independent_of_inj a _ _ _ _ _ _ len m (layout_inj ymap hymap))
    (Update.Lemmas.axpyS_inPlace a _ _ _ _ _ _ len m)

/-- **The entry of `axpyL` at the position of the work item `i`.** -/
theorem getElem_axpyL_dest {len n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout h(len) h(n)) (ys : R^[m])
    (ymap : Layout h(len) h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < len) (j : Fin m) (k : Fin n)
    (hj : loff ymap + i * lstr ymap = j.val) (hk : loff xmap + i * lstr xmap = k.val) :
    (axpyL a xs xmap ys ymap hymap)[j] = ROps.fma a xs[k] ys[j] := by
  unfold axpyL
  refine (StoreKernel.Lemmas.getElem_runInPlace axpyS _ (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (len : Grid) .here _ _ j).trans ?_
  have hj' : ((loff ymap : Nat) : Int) + (i : Int) * ((lstr ymap : Nat) : Int) = (j.val : Int) := by exact_mod_cast hj
  have hk' : ((loff xmap : Nat) : Int) + (i : Int) * ((lstr xmap : Nat) : Int) = (k.val : Int) := by exact_mod_cast hk
  have hd := Update.Lemmas.axpyS_destAt a (loff xmap : Int) (lstr xmap : Int) (loff ymap : Int) (lstr ymap : Int)
    (AnyBuf.ofTensor ys).view (AnyBuf.ofTensor xs).view len i 0
  have hv := Update.Lemmas.axpyS_valAt a (loff xmap : Int) (lstr xmap : Int) (loff ymap : Int) (lstr ymap : Int)
    (AnyBuf.ofTensor ys).view (AnyBuf.ofTensor xs).view len i 0
  have key := StoreKernel.Lemmas.evalSeq_dest axpyS
    (a, ((loff xmap : Int), ((lstr xmap : Int), ((loff ymap : Int), ((lstr ymap : Int), ())))))
    ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ())) len m
    (Update.Lemmas.axpyS_independent_of_inj a _ _ _ _ _ _ len m (layout_inj ymap hymap)) (initFn ys) (i := i) (s := 0) hi
    (by rw [Update.Lemmas.axpyS_countAt]; omega)
    (by rw [hd, hj']; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hj', hv, hj', hk', AnyBuf.Lemmas.read_ofTensor, AnyBuf.Lemmas.read_ofTensor] at key
  exact key

/-- **An entry of `axpyL` outside the destination layout is the entry of `ys`.** -/
theorem getElem_axpyL_other {len n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout h(len) h(n)) (ys : R^[m])
    (ymap : Layout h(len) h(m)) (hymap : ymap.Injective) (j : Fin m)
    (hno : ∀ i : Nat, i < len → loff ymap + i * lstr ymap ≠ j.val) :
    (axpyL a xs xmap ys ymap hymap)[j] = ys[j] := by
  unfold axpyL
  refine (StoreKernel.Lemmas.getElem_runInPlace axpyS _ (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (len : Grid) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched axpyS
    (a, ((loff xmap : Int), ((lstr xmap : Int), ((loff ymap : Int), ((lstr ymap : Int), ())))))
    ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ())) len m (initFn ys) j.val fun i s hi _ => ?_).trans
    (NumLean.KernelLang.Lemmas.initFn_fin ys j)
  rw [Update.Lemmas.axpyS_destAt]
  intro h
  exact hno i hi (by exact_mod_cast h)

open Classical in
/-- **Every entry of `axpyL`, in the form of NumLean's `getElem_tensorAxpy`**: inside the range of the destination
layout the fused `a * xs[xmap t] + ys[idx]` for the index `t` that goes to `idx`, outside it `ys[idx]`. -/
theorem getElem_axpyL {len n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout h(len) h(n)) (ys : R^[m])
    (ymap : Layout h(len) h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (axpyL a xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ROps.fma a (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (ymap.rangeNatInv idx hi).isLt)) ys[idx]
    else
      ys[idx] := by
  split
  · rename_i hi
    have hspec : (ymap.eval (ymap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hlt : (ymap.rangeNatInv idx hi).val.toScalar < len := by
      have := (ymap.rangeNatInv idx hi).isLt
      simpa using this
    rw [eval_leaf] at hspec
    exact getElem_axpyL_dest a xs xmap ys ymap hymap _ hlt ⟨idx, hidx⟩
      ⟨(xmap.eval (ymap.rangeNatInv idx hi).val).toScalar,
        FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (ymap.rangeNatInv idx hi).isLt⟩ hspec (eval_leaf xmap _).symm
  · rename_i hi
    refine getElem_axpyL_other a xs xmap ys ymap hymap ⟨idx, hidx⟩ fun i hil he => hi ?_
    exact ⟨FinHTuple.ofNatLt i hil, (eval_leaf ymap _).trans he⟩

/-- **`axpyL` is NumLean's `tensorAxpy`**, for flat layouts, whenever the fused product of the kernel model is
NumLean's `y + a * x` (over `ℝ`; on the floats once NumLean's update is fused too). -/
theorem axpyL_eq_tensorAxpy [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    (hfma : ∀ a x y : R, ROps.fma a x y = y + a * x)
    {len n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout h(len) h(n)) (ys : R^[m]) (ymap : Layout h(len) h(m))
    (hymap : ymap.Injective) :
    axpyL a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_axpyL,
    TensorRingOps.getElem_tensorAxpy]
  split
  · rw [hfma]
  · rfl

/-- **Over `ℝ`, `axpyL` is NumLean's `tensorAxpy`.** -/
theorem axpyL_eq_tensorAxpy_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {len n m : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout h(len) h(n)) (ys : ℝ^[m]) (ymap : Layout h(len) h(m))
    (hymap : ymap.Injective) :
    axpyL a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap :=
  axpyL_eq_tensorAxpy (fun a x y => by show a * x + y = y + a * x; ring) a xs xmap ys ymap hymap

/--
info: 'NumLean.Tests.KernelLang.Update.axpyL_eq_tensorAxpy_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms axpyL_eq_tensorAxpy_real

end NumLean.Tests.KernelLang.Update
