/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.Update

/-!
# Updates in place through NumLean's layouts: what they compute

The theorems about the operations of `Ops/Update.lean`, in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Update.lean`:

* `getElem_axpy`, `getElem_mul`, `getElem_scal`, `getElem_axpySelf`, `getElem_scatterOp`, `getElem_scatterOpt`:
  every entry of each result, in every model, in the form of the theorem of the class method with the fused
  product: inside the range of the destination layout the updated value for the index that goes there, outside it
  the old entry (for `update` itself: `Ops.Internal.getElem_update`);
* `axpy_eq_tensorAxpy` (whenever the fused product is `y + a * x`), `axpy_eq_tensorAxpy_real`,
  `axpySelf_eq_tensorAxpySelf`, `scal_eq_tensorScal`, `mul_eq_tensorMul`: over `ℝ` each is NumLean's method;
* `toVector_copySlice`: `copySlice` is `Vector.copySlice`, in every model.

The `@[csimp]` equations of `update` and `scal` (`update_eq_updateImpl`, `scal_eq_scalImpl`) are in
`Ops/Update.lean`; the rounding bounds are in `Ring/RoundingLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### `axpy` and `axpySelf` -/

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
  exact Internal.getElem_axpy a xs xmap ys ymap hymap idx hidx

/-- **`axpy` is NumLean's `tensorAxpy`**, for layouts of any shape, whenever the fused product of the kernel model
is NumLean's `y + a * x` (over `ℝ`; on the floats once NumLean's update is fused too). -/
theorem axpy_eq_tensorAxpy [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    (hfma : ∀ a x y : R, ROps.fma a x y = y + a * x)
    {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpy a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap :=
  Internal.axpy_eq_tensorAxpy hfma a xs xmap ys ymap hymap

/-- **Over `ℝ`, `axpy` is NumLean's `tensorAxpy`**, for layouts of any shape. -/
theorem axpy_eq_tensorAxpy_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {n m : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpy a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap :=
  Internal.axpy_eq_tensorAxpy_real a xs xmap ys ymap hymap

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

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

/-! ### `scatterOp`, `scal` and `mul` -/

section

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `scatterOp` at the position of the work item `i`.** -/
theorem getElem_scatterOp_dest {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : Fin shape.numel) (j : Fin cn)
    (hj : (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scatterOp op c P C cmap hc)[j] = op.eval c C[j] P[i] :=
  Internal.getElem_scatterOp_dest op c P C cmap hc i j hj

/-- **An entry of `scatterOp` outside the destination layout is the entry of `C`.** -/
theorem getElem_scatterOp_other {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (j : Fin cn)
    (hno : ∀ i : Fin shape.numel,
      (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scatterOp op c P C cmap hc)[j] = C[j] :=
  Internal.getElem_scatterOp_other op c P C cmap hc j hno

open Classical in
/-- **Every entry of `scatterOp`, in every model**: inside the range of the layout the update for the index `t`
that goes to `idx` (the operand is read at the row-major position of `t`), outside it `C[idx]`. -/
theorem getElem_scatterOp {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (scatterOp op c P C cmap hc)[idx]
      = if hi : idx ∈ cmap.rangeNat then op.eval c C[idx] P[IndexType.toFin (cmap.rangeNatInv idx hi)]
        else C[idx] :=
  Internal.getElem_scatterOp op c P C cmap hc idx hidx

end

variable {q : Rank} {shape : Shape q}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `scal` at the position of the work item `i`.** -/
theorem getElem_scal_dest {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scal a xs xmap hx)[j] = a * xs[j] :=
  Internal.getElem_scal_dest a xs xmap hx i j hj

/-- **An entry of `scal` outside the layout is the entry of `xs`.** -/
theorem getElem_scal_other {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (j : Fin n)
    (hno : ∀ i : Fin shape.numel,
      (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scal a xs xmap hx)[j] = xs[j] :=
  Internal.getElem_scal_other a xs xmap hx j hno

open Classical in
/-- **Every entry of `scal`, in every model**: inside the range of the layout `a * xs[idx]`, outside it
`xs[idx]`. -/
theorem getElem_scal {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (idx : Nat)
    (hidx : idx < n) :
    (scal a xs xmap hx)[idx] = if idx ∈ xmap.rangeNat then a * xs[idx] else xs[idx] :=
  Internal.getElem_scal a xs xmap hx idx hidx

open Classical in
/-- **Every entry of `mul`, in the form of NumLean's `getElem_tensorMul`**: inside the range of the destination
layout `ys[idx] * xs[xmap t]` for the index `t` that goes to `idx`, outside it `ys[idx]`. -/
theorem getElem_mul {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (mul xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] * (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (ymap.rangeNatInv idx hi).isLt))
    else
      ys[idx] := by
  exact Internal.getElem_mul xs xmap ys ymap hymap idx hidx

end

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- **Over `ℝ`, `scal` is NumLean's `tensorScal`.** -/
theorem scal_eq_tensorScal {n : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scal a xs xmap hx = TensorRingOps.tensorScal (Ks := Rs) a xs xmap hx :=
  Internal.scal_eq_tensorScal a xs xmap hx

/-- **Over `ℝ`, `mul` is NumLean's `tensorMul`.** -/
theorem mul_eq_tensorMul {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) :
    mul xs xmap ys ymap hy = TensorRingOps.tensorMul (Ks := Rs) xs xmap ys ymap hy :=
  Internal.mul_eq_tensorMul xs xmap ys ymap hy

end Real

end NumLean.KernelLang.Ops.Lemmas

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

section

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### `scatterOpt` -/

/-- **The entry of `scatterOpt` at the position of the work item `i`.** -/
theorem getElem_scatterOpt_dest {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : Fin shape.numel) (j : Fin cn)
    (hj : (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scatterOpt beta P C cmap hc)[j] = scatterOptValue beta P[i] C[j] :=
  Internal.getElem_scatterOpt_dest beta P C cmap hc i j hj

/-- **An entry of `scatterOpt` outside the destination layout is the entry of `C`.** -/
theorem getElem_scatterOpt_other {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (j : Fin cn)
    (hno : ∀ i : Fin shape.numel,
      (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scatterOpt beta P C cmap hc)[j] = C[j] :=
  Internal.getElem_scatterOpt_other beta P C cmap hc j hno

open Classical in
/-- **Every entry of `scatterOpt`, in every model**: inside the range of the layout the new value for the index
`t` that goes to `idx` (`P` is read at the row-major position of `t`), outside it `C[idx]`. -/
theorem getElem_scatterOpt {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (scatterOpt beta P C cmap hc)[idx]
      = if hi : idx ∈ cmap.rangeNat then scatterOptValue beta P[IndexType.toFin (cmap.rangeNatInv idx hi)] C[idx]
        else C[idx] :=
  Internal.getElem_scatterOpt beta P C cmap hc idx hidx

end

end NumLean.KernelLang.Ops.Lemmas

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

section

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### `copySlice` -/

/-- **`copySlice` is `Vector.copySlice`**, in every model. -/
theorem toVector_copySlice {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) :
    (copySlice src srcMap dst dstMap hdst).toVector = Vector.copySlice src.toVector srcMap dst.toVector dstMap hdst :=
  Internal.toVector_copySlice src srcMap dst dstMap hdst

end

end NumLean.KernelLang.Ops.Lemmas
