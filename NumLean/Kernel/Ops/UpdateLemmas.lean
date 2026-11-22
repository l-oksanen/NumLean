module

public import NumLean.Kernel.Ops.Internal.Update

/-!
# `tensorScal` and `tensorMul` through NumLean's layouts of any rank: what they compute

The theorems about `scatterOp`, `scal` and `mul` (`Ops/Update.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Update.lean`:

* `getElem_scatterOp`: **every entry of `scatterOp`, in every model**: inside the range of the layout the update
  `op.eval c C[idx] P[t]` for the index `t` that goes to `idx` (the operand is read at the row-major position of
  `t`), outside it `C[idx]`; `getElem_scatterOp_dest`, `getElem_scatterOp_other`: the same by work item;
* `getElem_scal`: **every entry of `scal`, in every model**: inside the range of the layout `a * xs[idx]`, outside
  it `xs[idx]`; `getElem_scal_dest`, `getElem_scal_other`: the two cases;
* `getElem_mul`: **every entry of `mul`, in every model, in the form of NumLean's `getElem_tensorMul`**;
* `scal_eq_tensorScal`, `mul_eq_tensorMul`: **over `ℝ`, `scal` and `mul` are NumLean's `tensorScal` and
  `tensorMul`**.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

/-! ### Proved in `Ops/Internal/Update.lean` -/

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
  rw [Internal.mul_eq]
  exact Internal.getElem_mulRef xs xmap ys ymap hymap idx hidx

end

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- **Over `ℝ`, `scal` is NumLean's `tensorScal`.** -/
theorem scal_eq_tensorScal {n : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scal a xs xmap hx = TensorRingOps.tensorScal (Ks := Rs) a xs xmap hx :=
  (Internal.scal_eq a xs xmap hx).trans (Internal.scalRef_eq_tensorScal a xs xmap hx)

/-- **Over `ℝ`, `mul` is NumLean's `tensorMul`.** -/
theorem mul_eq_tensorMul {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) :
    mul xs xmap ys ymap hy = TensorRingOps.tensorMul (Ks := Rs) xs xmap ys ymap hy :=
  (Internal.mul_eq xs xmap ys ymap hy).trans (Internal.mulRef_eq_tensorMul xs xmap ys ymap hy)

end Real

end NumLean.KernelLang.Ops.Lemmas
