/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Ops

/-!
# Complex operations through NumLean's layouts of any rank: what they compute

The theorems about the operations of `Complex/Ops.lean`, in the namespace `Ops.Lemmas`, proved in
`Complex/Internal/Ops.lean`:

* `getElem_cupdFlat_dest`, `getElem_cupdFlat_other`: the scalars of the flat storage after `cupdFlat`;
* `getElem_cupd_dest`, `getElem_cupd_other`, `getElem_cupd`, `getElem_cupd_noX`: **every entry of `cupd`, in
  every model**, in terms of the update on pairs (`Cx.Op.eval`, the arithmetic of the kernel functions on
  `real[2]`): inside the range of the destination layout
  `Cx.ofPair (op.eval (toPair a) (toPair ys[idx]) P[xmap t])`, outside it `ys[idx]`;
* `getElem_caxpy`, `getElem_cmul`, `getElem_cscal`, `toVector_caxpy`: every entry in the form of NumLean's
  `getElem_tensorAxpy`, `getElem_tensorMul`, `getElem_tensorScal`, for every complex scalar that computes on
  pairs (`ComplexPairArith`);
* `caxpy_eq_tensorAxpy`, `cmul_eq_tensorMul`, `cscal_eq_tensorScal`: **the operations are NumLean's
  `TensorRingOps` methods**, for every complex scalar that computes on pairs and every lawful instance: over `ℂ`
  (the exact model), and on `Complex64` and `Complex32` (bit for bit: nothing is fused).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

section Flat

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

variable [KernelOps R]

/-- **The scalars of the entry of `cupdFlat` at the position of the work item `i`**: the update of the old
entry with the entry of the operand at the position of the work item in its layout. -/
theorem getElem_cupdFlat_dest (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2))
    (P : Tensor (SmallTensor R h(2)) (Fin k)) (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2)))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < shape.numel) (j : Fin m)
    (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val) (c : Fin 2) :
    (cupdFlat op a P xmap ys ymap hymap)[(⟨2 * j.val + c.val, by have := j.isLt; omega⟩ : Fin (m * 2))]
      = SmallTensor.getFlat (s := h(2))
          (op.eval a (Cx.mk ys[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (m * 2))]
              ys[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (m * 2))])
            (if op.usesX then (AnyBuf.ofTensorArr P).view.read
                (((xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int)
              else 0)) c :=
  Internal.getElem_cupdFlat_dest op a P xmap ys ymap hymap i hi j hj c

/-- **A scalar of `cupdFlat` outside the destination layout is the scalar of `ys`.** -/
theorem getElem_cupdFlat_other (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2))
    (P : Tensor (SmallTensor R h(2)) (Fin k)) (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2)))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (j : Fin m)
    (hno : ∀ (i : Nat) (hi : i < shape.numel),
      (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar ≠ j.val) (c : Fin 2) :
    (cupdFlat op a P xmap ys ymap hymap)[(⟨2 * j.val + c.val, by have := j.isLt; omega⟩ : Fin (m * 2))]
      = ys[(⟨2 * j.val + c.val, by have := j.isLt; omega⟩ : Fin (m * 2))] :=
  Internal.getElem_cupdFlat_other op a P xmap ys ymap hymap j hno c

end Flat

section Scalar

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

variable [KernelOps R]

/-- **The entry of `cupd` at the position of the work item `i`**, as the complex scalar of the update on
pairs. -/
theorem getElem_cupd_dest (op : Cx.Op) {n m k : Nat} (a : K) (P : Tensor (SmallTensor R h(2)) (Fin k))
    (xmap : Layout shape h(n)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : Nat) (hi : i < shape.numel) (j : Fin m)
    (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val) :
    (cupd op a P xmap ys ymap hymap)[j]
      = Cx.ofPair (op.eval (Cx.toPair a) (Cx.toPair ys[j])
          (if op.usesX then (AnyBuf.ofTensorArr P).view.read
              (((xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int)
            else 0)) :=
  Internal.getElem_cupd_dest op a P xmap ys ymap hymap i hi j hj

/-- **An entry of `cupd` outside the destination layout is the entry of `ys`.** -/
theorem getElem_cupd_other (op : Cx.Op) {n m k : Nat} (a : K) (P : Tensor (SmallTensor R h(2)) (Fin k))
    (xmap : Layout shape h(n)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (j : Fin m)
    (hno : ∀ (i : Nat) (hi : i < shape.numel),
      (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar ≠ j.val) :
    (cupd op a P xmap ys ymap hymap)[j] = ys[j] :=
  Internal.getElem_cupd_other op a P xmap ys ymap hymap j hno

open Classical in
/-- **Every entry of `cupd`**, for an operand `P` of the size of its layout: inside the range of the destination
layout the complex scalar of the update on pairs, for the index `t` that goes to `idx`; outside it `ys[idx]`. In
every model. -/
theorem getElem_cupd (op : Cx.Op) {n m : Nat} (a : K) (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (idx : Nat) (hidx : idx < m) :
    (cupd op a P xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      Cx.ofPair (op.eval (Cx.toPair a) (Cx.toPair ys[idx])
        (if op.usesX then P[(⟨(xmap.eval (ymap.rangeNatInv idx hi).val).toScalar,
            FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (ymap.rangeNatInv idx hi).isLt⟩ : Fin n)]
          else 0))
    else
      ys[idx] :=
  Internal.getElem_cupd op a P xmap ys ymap hymap idx hidx

open Classical in
/-- **Every entry of `cupd` for an update that does not read its operand** (`scal`): the operand may have any
length. -/
theorem getElem_cupd_noX (op : Cx.Op) (hop : op.usesX = false) {n m k : Nat} (a : K)
    (P : Tensor (SmallTensor R h(2)) (Fin k)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (cupd op a P xmap ys ymap hymap)[idx]
    =
    if _hi : idx ∈ ymap.rangeNat then Cx.ofPair (op.eval (Cx.toPair a) (Cx.toPair ys[idx]) 0) else ys[idx] :=
  Internal.getElem_cupd_noX op hop a P xmap ys ymap hymap idx hidx

section Arith

variable [ComplexPairArith R K]

open Classical in
/-- **Every entry of `caxpy`, in the form of NumLean's `getElem_tensorAxpy`**: inside the range of the
destination layout `ys[idx] + a * xs[xmap t]` for the index `t` that goes to `idx`, outside it `ys[idx]`. For
every complex scalar that computes on pairs, floats included. -/
theorem getElem_caxpy {n m : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (caxpy a xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] + a * (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (ymap.rangeNatInv idx hi).isLt))
    else
      ys[idx] :=
  Internal.getElem_caxpy a xs xmap ys ymap hymap idx hidx

open Classical in
/-- **Every entry of `cmul`, in the form of NumLean's `getElem_tensorMul`.** -/
theorem getElem_cmul {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (cmul xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] * (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (ymap.rangeNatInv idx hi).isLt))
    else
      ys[idx] :=
  Internal.getElem_cmul xs xmap ys ymap hymap idx hidx

open Classical in
/-- **Every entry of `cscal`, in the form of NumLean's `getElem_tensorScal`.** -/
theorem getElem_cscal {n : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (cscal a xs xmap hxmap)[idx] = if _hi : idx ∈ xmap.rangeNat then a * xs[idx] else xs[idx] :=
  Internal.getElem_cscal a xs xmap hxmap idx hidx

/-- **`caxpy` computes the `Vector` specification of `tensorAxpy`**, for every complex scalar that computes on
pairs, floats included: the law `LawfulTensorRingOps.toVector_tensorAxpy` of an instance whose `tensorAxpy` is
`caxpy`. -/
theorem toVector_caxpy {n m : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    (caxpy a xs xmap ys ymap hymap).toVector = Vector.tensorAxpy a xs.toVector xmap ys.toVector ymap hymap :=
  Internal.toVector_caxpy a xs xmap ys ymap hymap

variable [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

/-- **`caxpy` is NumLean's `tensorAxpy`**, for layouts of any shape and every complex scalar that computes on
pairs: over `ℂ`, and bit for bit on `Complex64` and `Complex32` (the kernel does the operations of the complex
scalar in the same order; nothing is fused). -/
theorem caxpy_eq_tensorAxpy {n m : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    caxpy a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Ks) a xs xmap ys ymap hymap :=
  Internal.caxpy_eq_tensorAxpy a xs xmap ys ymap hymap

/-- **`cmul` is NumLean's `tensorMul`**, for every complex scalar that computes on pairs. -/
theorem cmul_eq_tensorMul {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    cmul xs xmap ys ymap hymap = TensorRingOps.tensorMul (Ks := Ks) xs xmap ys ymap hymap :=
  Internal.cmul_eq_tensorMul xs xmap ys ymap hymap

/-- **`cscal` is NumLean's `tensorScal`**, for every complex scalar that computes on pairs. -/
theorem cscal_eq_tensorScal {n : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) :
    cscal a xs xmap hxmap = TensorRingOps.tensorScal (Ks := Ks) a xs xmap hxmap :=
  Internal.cscal_eq_tensorScal a xs xmap hxmap

end Arith

end Scalar

end NumLean.KernelLang.Ops.Lemmas
