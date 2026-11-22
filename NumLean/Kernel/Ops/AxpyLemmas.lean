module

public import NumLean.Kernel.Ops.Internal.Axpy

/-!
# `tensorAxpy` and `tensorAxpySelf` through NumLean's layouts of any rank: what they compute

The theorems about `axpy` and `axpySelf` (`Ops/Axpy.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Axpy.lean`:

* `getElem_axpy`: **every entry of `axpy`, in every model, in the form of NumLean's `getElem_tensorAxpy`** with the
  fused product: inside the range of the destination layout `fma a xs[xmap t] ys[idx]` for the index `t` that goes
  to `idx`, outside it `ys[idx]`;
* `axpy_eq_tensorAxpy`: **`axpy` is NumLean's `tensorAxpy`** whenever the fused product is `y + a * x`;
  `axpy_eq_tensorAxpy_real`: over `ℝ`;
* `getElem_axpySelf`: every entry of `axpySelf`, in the form of NumLean's `getElem_tensorAxpySelf` with the fused
  product; `axpySelf_eq_tensorAxpySelf`: over `ℝ` it is NumLean's `tensorAxpySelf`;
* `axpy_posX`, `axpy_posY`, `axpy_posY_inj`, `axpySelf_disj` (in `Ops/Axpy.lean`): the positions the kernel
  computes for the work item `i` are the entries the layouts send the index `fromFin i` to, an injective layout
  sends different work items to different positions, and disjoint layouts never share one.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

open Classical in
/-- **Every entry of `axpy`, in the form of NumLean's `getElem_tensorAxpy`**: inside the range of the destination
layout the fused `a * xs[xmap t] + ys[idx]` for the index `t` that goes to `idx`, outside it `ys[idx]`. -/
theorem getElem_axpy {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (axpy a xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ROps.fma a (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (ymap.rangeNatInv idx hi).isLt)) ys[idx]
    else
      ys[idx] := by
  rw [Internal.axpy_eq]
  exact Internal.getElem_axpyRef a xs xmap ys ymap hymap idx hidx

/-- **`axpy` is NumLean's `tensorAxpy`**, for layouts of any shape, whenever the fused product of the kernel model
is NumLean's `y + a * x` (over `ℝ`; on the floats once NumLean's update is fused too). -/
theorem axpy_eq_tensorAxpy [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    (hfma : ∀ a x y : R, ROps.fma a x y = y + a * x)
    {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpy a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap :=
  (Internal.axpy_eq a xs xmap ys ymap hymap).trans (Internal.axpyRef_eq_tensorAxpy hfma a xs xmap ys ymap hymap)

/-- **Over `ℝ`, `axpy` is NumLean's `tensorAxpy`**, for layouts of any shape. -/
theorem axpy_eq_tensorAxpy_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {n m : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpy a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap :=
  (Internal.axpy_eq a xs xmap ys ymap hymap).trans (Internal.axpyRef_eq_tensorAxpy_real a xs xmap ys ymap hymap)

open Classical in
/-- **Every entry of `axpySelf`, in the form of NumLean's `getElem_tensorAxpySelf`**: inside the range of the
destination layout the fused `a * data[srcMap t] + data[idx]` for the index `t` that goes to `idx`, outside it
`data[idx]`. -/
theorem getElem_axpySelf {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (idx : Nat) (hidx : idx < n) :
    (axpySelf a data srcMap dstMap hd h)[idx]
    =
    if hi : idx ∈ dstMap.rangeNat then
      ROps.fma a (data[srcMap (dstMap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt srcMap _
        (dstMap.rangeNatInv idx hi).isLt)) data[idx]
    else
      data[idx] :=
  Internal.getElem_axpySelf a data srcMap dstMap hd h idx hidx

open Classical in
/-- **Over `ℝ`, `axpySelf` is NumLean's `tensorAxpySelf`**, for layouts of any shape. -/
theorem axpySelf_eq_tensorAxpySelf {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {n : Nat} (a : ℝ) (data : ℝ^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) :
    axpySelf a data srcMap dstMap hd h = TensorRingOps.tensorAxpySelf (Ks := Rs) a data srcMap dstMap hd h := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_axpySelf,
    TensorRingOps.getElem_tensorAxpySelf]
  split
  · show _ * _ + _ = _
    exact add_comm _ _
  · rfl

end NumLean.KernelLang.Ops.Lemmas
