/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Spec.TensorTypeLemmas
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Tensor.BasicLemmas

/-!
# Updates in place through NumLean's layouts: the proofs

The proofs behind `Ops/UpdateLemmas.lean`, in the namespace `Ops.Internal`, about the operations of
`Ops/Update.lean`:

* `getElem_update_dest`, `getElem_update_other`, `getElem_update`: the entries of `update` at a destination and
  elsewhere; from them `getElem_axpy`, `getElem_mul`, and the same three theorems for `axpySelf`, `scatterOp`,
  `scal`, `scatterOpt`;
* `axpy_eq_tensorAxpy`, `axpy_eq_tensorAxpy_real`, `scal_eq_tensorScal`, `mul_eq_tensorMul`,
  `axpySelfRef_eq_tensorAxpySelf`: over `ℝ` each is the method of `TensorRingOps`;
* `toVector_copySlice`: `copySlice` is `Vector.copySlice`.

`Ops.axpySelfRef` (defined here, in the namespace `Ops`) is `tensorAxpySelf` by a gather of the source and
`scatterOp .axpy`: the form through which `axpySelf` is proved equal to the method (`axpySelf_eq`: `axpySelf` is
`axpySelfRef`; `axpySelfRef_eq_tensorAxpySelf`) and through which its rounding bound is proved
(`Ring/Internal/RoundingUpdate.lean`). No structure calls it.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### `axpySelfRef`: `axpySelf` by a gather, for the proofs -/

/-- **`data[dst t] := a * data[src t] + data[dst t]` by a gather of the source**, then `scatterOp .axpy` into the
destination layout: a form of `Ops.axpySelf` for the proofs (the disjointness of the layouts is not an argument).
`Ops.axpySelf` is equal to it (`Ops.Internal.axpySelf_eq`). -/
@[jit_unfold]
def axpySelfRef {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) : R^[n] :=
  scatterOp .axpy a (Layout.gather data srcMap) data dstMap hd

end NumLean.KernelLang.Ops

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### The entries of `update` -/

/-- **The entry of `update` at the position of the work item `i`.** -/
theorem getElem_update_dest {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < shape.numel) (j : Fin m)
    (k : Fin n) (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (update op c xs xmap ys ymap hymap)[j] = op.eval c ys[j] xs[k] := by
  unfold update
  refine (StoreKernel.Lemmas.getElem_runInPlace (updN op (Layout.grid2 xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (Layout.grid2 xmap ymap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.updN_destAt (rm := false) op (Layout.grid2 xmap ymap).dims.length c (Layout.ints2 xmap ymap)
    (AnyBuf.ofTensor ys).view (AnyBuf.ofTensor xs).view (Layout.grid2 xmap ymap) i 0
  have hv := Update.Lemmas.updN_valAt (rm := false) op (Layout.grid2 xmap ymap).dims.length c (Layout.ints2 xmap ymap)
    (AnyBuf.ofTensor ys).view (AnyBuf.ofTensor xs).view (Layout.grid2 xmap ymap) i 0
  simp only [updN.yB, updN.xAt] at hd hv
  rw [Layout.Lemmas.posN_ints2_y xmap ymap i hi, hj] at hd
  rw [Layout.Lemmas.posN_ints2_y xmap ymap i hi, Layout.Lemmas.posN_ints2_x xmap ymap i hi, hj, hk, AnyBuf.Lemmas.read_ofTensor,
    AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (updN op (Layout.grid2 xmap ymap).dims.length)
    (c, Env.ints (Layout.ints2 xmap ymap) _) ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ()))
    (Layout.grid2 xmap ymap) m
    (Update.Lemmas.updN_independent op _ c _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap)) (initFn ys) (i := i)
    (s := 0) hi (by rw [Update.Lemmas.updN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `update` outside the destination layout is the entry of `ys`.** -/
theorem getElem_update_other {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (j : Fin m)
    (hno : ∀ (i : Nat) (hi : i < shape.numel),
      (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar ≠ j.val) :
    (update op c xs xmap ys ymap hymap)[j] = ys[j] := by
  unfold update
  refine (StoreKernel.Lemmas.getElem_runInPlace (updN op (Layout.grid2 xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (Layout.grid2 xmap ymap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (updN op (Layout.grid2 xmap ymap).dims.length)
    (c, Env.ints (Layout.ints2 xmap ymap) _) ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ()))
    (Layout.grid2 xmap ymap) m (initFn ys) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin ys j)
  rw [Update.Lemmas.updN_destAt]
  simp only [updN.yB]
  rw [Layout.Lemmas.posN_ints2_y xmap ymap i hi]
  intro h
  exact hno i hi (by exact_mod_cast h)

open Classical in
/-- **Every entry of `update`**: inside the range of the destination layout `op.eval c ys[idx] xs[xmap t]` for
the index `t` that goes to `idx`, outside it `ys[idx]`. -/
theorem getElem_update {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (update op c xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      op.eval c ys[idx] (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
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
    exact getElem_update_dest op c xs xmap ys ymap hymap _ (IndexType.toFin (ymap.rangeNatInv idx hi)).isLt
      ⟨idx, hidx⟩ ⟨(xmap.eval (ymap.rangeNatInv idx hi).val).toScalar,
        FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (ymap.rangeNatInv idx hi).isLt⟩ hsp' hx
  · rename_i hi
    refine getElem_update_other op c xs xmap ys ymap hymap ⟨idx, hidx⟩ fun i hil he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i, hil⟩, he⟩

/-! ### The entries of `axpy` -/

/-- **The entry of `axpy` at the position of the work item `i`.** -/
theorem getElem_axpy_dest {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < shape.numel) (j : Fin m) (k : Fin n)
    (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (axpy a xs xmap ys ymap hymap)[j] = ROps.fma a xs[k] ys[j] :=
  getElem_update_dest .axpy a xs xmap ys ymap hymap i hi j k hj hk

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
      ys[idx] :=
  getElem_update .axpy a xs xmap ys ymap hymap idx hidx

/-- **`axpy` is NumLean's `tensorAxpy`**, for layouts of any shape, whenever the fused product of the kernel
model is NumLean's `y + a * x` (over `ℝ`; on the floats once NumLean's update is fused too). -/
theorem axpy_eq_tensorAxpy [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    (hfma : ∀ a x y : R, ROps.fma a x y = y + a * x)
    {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpy a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_axpy,
    TensorRingOps.getElem_tensorAxpy]
  split
  · rw [hfma]
  · rfl

/-- **Over `ℝ`, `axpy` is NumLean's `tensorAxpy`**, for layouts of any shape. -/
theorem axpy_eq_tensorAxpy_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {n m : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpy a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap :=
  axpy_eq_tensorAxpy (fun a x y => by show a * x + y = y + a * x; ring) a xs xmap ys ymap hymap

/-! ### The entries of `axpySelf` -/

/-- **The entry of `axpySelf` at the destination position of the work item `i`**: the fused
`a * data[src] + data[dst]`, both read in the tensor before the update. -/
theorem getElem_axpySelf_dest {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (i : Nat) (hi : i < shape.numel)
    (j k : Fin n) (hj : (dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (srcMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (axpySelf a data srcMap dstMap hd h)[j] = ROps.fma a data[k] data[j] := by
  unfold axpySelf
  refine (StoreKernel.Lemmas.getElem_runInPlace (axpySelfN (Layout.grid2 srcMap dstMap).dims.length) _
    (AnyBuf.ofTensor data, ()) (Layout.grid2 srcMap dstMap) .here _ _ j).trans ?_
  have hdst := Update.Lemmas.axpySelfN_destAt (Layout.grid2 srcMap dstMap).dims.length a (Layout.ints2 srcMap dstMap)
    (AnyBuf.ofTensor data).view (Layout.grid2 srcMap dstMap) i 0
  have hv := Update.Lemmas.axpySelfN_valAt (Layout.grid2 srcMap dstMap).dims.length a (Layout.ints2 srcMap dstMap)
    (AnyBuf.ofTensor data).view (Layout.grid2 srcMap dstMap) i 0
  rw [Layout.Lemmas.posN_ints2_y srcMap dstMap i hi, hj] at hdst
  rw [Layout.Lemmas.posN_ints2_y srcMap dstMap i hi, Layout.Lemmas.posN_ints2_x srcMap dstMap i hi, hj, hk, AnyBuf.Lemmas.read_ofTensor,
    AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (axpySelfN (Layout.grid2 srcMap dstMap).dims.length)
    (a, Env.ints (Layout.ints2 srcMap dstMap) _) ((AnyBuf.ofTensor data).view, ()) (Layout.grid2 srcMap dstMap) n
    (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd)) (initFn data) (i := i)
    (s := 0) hi (by rw [Update.Lemmas.axpySelfN_countAt]; omega)
    (by rw [hdst]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hdst, hv] at key
  exact key

/-- **An entry of `axpySelf` outside the destination layout is the entry of `data`.** -/
theorem getElem_axpySelf_other {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (j : Fin n)
    (hno : ∀ (i : Nat) (hi : i < shape.numel),
      (dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar ≠ j.val) :
    (axpySelf a data srcMap dstMap hd h)[j] = data[j] := by
  unfold axpySelf
  refine (StoreKernel.Lemmas.getElem_runInPlace (axpySelfN (Layout.grid2 srcMap dstMap).dims.length) _
    (AnyBuf.ofTensor data, ()) (Layout.grid2 srcMap dstMap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (axpySelfN (Layout.grid2 srcMap dstMap).dims.length)
    (a, Env.ints (Layout.ints2 srcMap dstMap) _) ((AnyBuf.ofTensor data).view, ()) (Layout.grid2 srcMap dstMap) n
    (initFn data) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin data j)
  rw [Update.Lemmas.axpySelfN_destAt, Layout.Lemmas.posN_ints2_y srcMap dstMap i hi]
  intro he
  exact hno i hi (by exact_mod_cast he)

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
    exact getElem_axpySelf_dest a data srcMap dstMap hd h _ (IndexType.toFin (dstMap.rangeNatInv idx hi)).isLt
      ⟨idx, hidx⟩ ⟨(srcMap.eval (dstMap.rangeNatInv idx hi).val).toScalar,
        FinHTupleMap.Lemmas.eval_toScalar_lt srcMap _ (dstMap.rangeNatInv idx hi).isLt⟩ hsp' hx
  · rename_i hi
    refine getElem_axpySelf_other a data srcMap dstMap hd h ⟨idx, hidx⟩ fun i hil he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i, hil⟩, he⟩
end NumLean.KernelLang.Ops.Internal

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### The entries of `scatterOp` -/

/-- **The entry of `scatterOp` at the position of the work item `i`.** -/
theorem getElem_scatterOp_dest {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : Fin shape.numel) (j : Fin cn)
    (hj : (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scatterOp op c P C cmap hc)[j] = op.eval c C[j] P[i] := by
  have hpos := Layout.Lemmas.posN_ints0 cmap i.val i.isLt
  rw [hj] at hpos
  unfold scatterOp
  refine (StoreKernel.Lemmas.getElem_runInPlace (updN op (Layout.grid1 cmap).dims.length true) _
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.updN_destAt (rm := true) op (Layout.grid1 cmap).dims.length c (Layout.ints0 cmap)
    (AnyBuf.ofTensor C).view (AnyBuf.ofTensor P).view (Layout.grid1 cmap) i.val 0
  have hv := Update.Lemmas.updN_valAt (rm := true) op (Layout.grid1 cmap).dims.length c (Layout.ints0 cmap)
    (AnyBuf.ofTensor C).view (AnyBuf.ofTensor P).view (Layout.grid1 cmap) i.val 0
  simp only [updN.yB, updN.xAt] at hd hv
  rw [hpos] at hd
  rw [hpos, AnyBuf.Lemmas.read_ofTensor, AnyBuf.Lemmas.read_ofTensor P i] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (updN op (Layout.grid1 cmap).dims.length true)
    (c, Env.ints (Layout.ints0 cmap) _) ((AnyBuf.ofTensor C).view, ((AnyBuf.ofTensor P).view, ()))
    (Layout.grid1 cmap) cn
    (Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc)) (initFn C)
    (i := i.val) (s := 0) i.isLt (by rw [Update.Lemmas.updN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `scatterOp` outside the destination layout is the entry of `C`.** -/
theorem getElem_scatterOp_other {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (j : Fin cn)
    (hno : ∀ i : Fin shape.numel,
      (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scatterOp op c P C cmap hc)[j] = C[j] := by
  unfold scatterOp
  refine (StoreKernel.Lemmas.getElem_runInPlace (updN op (Layout.grid1 cmap).dims.length true) _
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (updN op (Layout.grid1 cmap).dims.length true)
    (c, Env.ints (Layout.ints0 cmap) _) ((AnyBuf.ofTensor C).view, ((AnyBuf.ofTensor P).view, ()))
    (Layout.grid1 cmap) cn (initFn C) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin C j)
  rw [Update.Lemmas.updN_destAt]
  simp only [updN.yB]
  rw [Layout.Lemmas.posN_ints0 cmap i hi]
  intro h
  exact hno ⟨i, hi⟩ (by exact_mod_cast h)

open Classical in
/-- **Every entry of `scatterOp`, in every model**: inside the range of the layout the update for the index `t`
that goes to `idx` (the operand is read at the row-major position of `t`), outside it `C[idx]`. -/
theorem getElem_scatterOp {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (scatterOp op c P C cmap hc)[idx]
      = if hi : idx ∈ cmap.rangeNat then op.eval c C[idx] P[IndexType.toFin (cmap.rangeNatInv idx hi)]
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

end NumLean.KernelLang.Ops.Internal

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

variable {q : Rank} {shape : Shape q}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### The entries of `mul` and of `scal` -/

/-- **The entry of `mul` at the position of the work item `i`.** -/
theorem getElem_mul_dest {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < shape.numel) (j : Fin m) (k : Fin n)
    (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (mul xs xmap ys ymap hymap)[j] = ys[j] * xs[k] :=
  getElem_update_dest .mul 0 xs xmap ys ymap hymap i hi j k hj hk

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
      ys[idx] :=
  getElem_update .mul 0 xs xmap ys ymap hymap idx hidx

/-- **The entry of `scal` at the position of the work item `i`.** -/
theorem getElem_scal_dest {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scal a xs xmap hx)[j] = a * xs[j] := by
  have hpos := Layout.Lemmas.posN_ints0 xmap i.val i.isLt
  rw [hj] at hpos
  unfold scal
  refine (StoreKernel.Lemmas.getElem_runInPlace (scalN (Layout.grid1 xmap).dims.length) _
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.scalN_destAt (Layout.grid1 xmap).dims.length a (Layout.ints0 xmap)
    (AnyBuf.ofTensor xs).view (Layout.grid1 xmap) i.val 0
  have hv := Update.Lemmas.scalN_valAt (Layout.grid1 xmap).dims.length a (Layout.ints0 xmap)
    (AnyBuf.ofTensor xs).view (Layout.grid1 xmap) i.val 0
  rw [hpos] at hd
  rw [hpos, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (scalN (Layout.grid1 xmap).dims.length)
    (a, Env.ints (Layout.ints0 xmap) _) ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) n
    (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx)) (initFn xs)
    (i := i.val) (s := 0) i.isLt (by rw [Update.Lemmas.scalN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `scal` outside the layout is the entry of `xs`.** -/
theorem getElem_scal_other {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (j : Fin n)
    (hno : ∀ i : Fin shape.numel,
      (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scal a xs xmap hx)[j] = xs[j] := by
  unfold scal
  refine (StoreKernel.Lemmas.getElem_runInPlace (scalN (Layout.grid1 xmap).dims.length) _
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (scalN (Layout.grid1 xmap).dims.length)
    (a, Env.ints (Layout.ints0 xmap) _) ((AnyBuf.ofTensor xs).view, ())
    (Layout.grid1 xmap) n (initFn xs) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin xs j)
  rw [Update.Lemmas.scalN_destAt, Layout.Lemmas.posN_ints0 xmap i hi]
  intro h
  exact hno ⟨i, hi⟩ (by exact_mod_cast h)

open Classical in
/-- **Every entry of `scal`, in every model**: inside the range of the layout `a * xs[idx]`, outside it
`xs[idx]`. -/
theorem getElem_scal {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (idx : Nat)
    (hidx : idx < n) :
    (scal a xs xmap hx)[idx] = if idx ∈ xmap.rangeNat then a * xs[idx] else xs[idx] := by
  split
  · rename_i hi
    have hspec : (xmap.eval (xmap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (xmap.rangeNatInv idx hi))
        = xmap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    rw [← hft] at hspec
    exact getElem_scal_dest a xs xmap hx (IndexType.toFin (xmap.rangeNatInv idx hi)) ⟨idx, hidx⟩ hspec
  · rename_i hi
    refine getElem_scal_other a xs xmap hx ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

/-! ### `axpySelf` is `axpySelfRef` -/

open Classical in
/-- **Every entry of `axpySelfRef`, in the form of NumLean's `getElem_tensorAxpySelf`**: the same expression as
`getElem_axpySelf`. -/
theorem getElem_axpySelfRef {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (idx : Nat) (hidx : idx < n) :
    (axpySelfRef a data srcMap dstMap hd)[idx]
    =
    if hi : idx ∈ dstMap.rangeNat then
      ROps.fma a (data[srcMap (dstMap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt srcMap _
        (dstMap.rangeNatInv idx hi).isLt)) data[idx]
    else
      data[idx] := by
  unfold axpySelfRef
  rw [getElem_scatterOp]
  split
  · rw [Layout.Lemmas.getElem_gather]
    simp only [IndexType.fromFin_toFin]
    rfl
  · rfl

/-- **`axpySelf` is `axpySelfRef`**: the launch in place stores what the gather and the launch store, entry by
entry, in every model. So the theorems about `axpySelfRef` (the equality with NumLean's `tensorAxpySelf` over the
reals, the rounding bound) hold for `axpySelf`. -/
theorem axpySelf_eq {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) :
    axpySelf a data srcMap dstMap hd h = axpySelfRef a data srcMap dstMap hd := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_axpySelf,
    getElem_axpySelfRef]

end

/-! ### Over `ℝ`: `scal`, `mul` and `axpySelf` are the methods of the class -/

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

open Classical in
/-- **Over `ℝ`, `scal` is NumLean's `tensorScal`.** -/
theorem scal_eq_tensorScal {n : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scal a xs xmap hx = TensorRingOps.tensorScal (Ks := Rs) a xs xmap hx := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_scal,
    TensorRingOps.getElem_tensorScal]
  split <;> rfl

open Classical in
/-- **Over `ℝ`, `mul` is NumLean's `tensorMul`.** -/
theorem mul_eq_tensorMul {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) :
    mul xs xmap ys ymap hy = TensorRingOps.tensorMul (Ks := Rs) xs xmap ys ymap hy := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_mul,
    TensorRingOps.getElem_tensorMul]

open Classical in
/-- **Over `ℝ`, `axpySelfRef` is NumLean's `tensorAxpySelf`.** -/
theorem axpySelfRef_eq_tensorAxpySelf {n : Nat} (a : ℝ) (data : ℝ^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    axpySelfRef a data srcMap dstMap hd = TensorRingOps.tensorAxpySelf (Ks := Rs) a data srcMap dstMap hd h := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold axpySelfRef
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_scatterOp,
    TensorRingOps.getElem_tensorAxpySelf]
  split
  · rw [Layout.Lemmas.getElem_gather]
    simp only [IndexType.fromFin_toFin]
    exact add_comm _ _
  · rfl

end Real

end NumLean.KernelLang.Ops.Internal

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor


variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### The entries of `scatterOpt` -/

/-- **The entry of `scatterOpt` at the position of the work item `i`.** -/
theorem getElem_scatterOpt_dest {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : Fin shape.numel) (j : Fin cn)
    (hj : (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scatterOpt beta P C cmap hc)[j] = scatterOptValue beta P[i] C[j] := by
  cases beta with
  | none => exact getElem_scatterOp_dest .set 0 P C cmap hc i j hj
  | some β => exact getElem_scatterOp_dest .xpby β P C cmap hc i j hj

/-- **An entry of `scatterOpt` outside the destination layout is the entry of `C`.** -/
theorem getElem_scatterOpt_other {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (j : Fin cn)
    (hno : ∀ i : Fin shape.numel,
      (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scatterOpt beta P C cmap hc)[j] = C[j] := by
  cases beta with
  | none => exact getElem_scatterOp_other .set 0 P C cmap hc j hno
  | some β => exact getElem_scatterOp_other .xpby β P C cmap hc j hno

open Classical in
/-- **Every entry of `scatterOpt`, in every model**: inside the range of the layout the new value for the index
`t` that goes to `idx` (`P` is read at the row-major position of `t`), outside it `C[idx]`. -/
theorem getElem_scatterOpt {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (scatterOpt beta P C cmap hc)[idx]
      = if hi : idx ∈ cmap.rangeNat then scatterOptValue beta P[IndexType.toFin (cmap.rangeNatInv idx hi)] C[idx]
        else C[idx] := by
  split
  · rename_i hi
    have hspec : (cmap.eval (cmap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (cmap.rangeNatInv idx hi))
        = cmap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    rw [← hft] at hspec
    exact getElem_scatterOpt_dest beta P C cmap hc (IndexType.toFin (cmap.rangeNatInv idx hi)) ⟨idx, hidx⟩ hspec
  · rename_i hi
    refine getElem_scatterOpt_other beta P C cmap hc ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

end NumLean.KernelLang.Ops.Internal

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### `copySlice` -/

/-- **`copySlice` is `Vector.copySlice`**, in every model. -/
theorem toVector_copySlice {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) :
    (copySlice src srcMap dst dstMap hdst).toVector = Vector.copySlice src.toVector srcMap dst.toVector dstMap hdst := by
  apply Vector.ext
  intro idx hidx
  rw [Vector.getElem_copySlice, Tensor.Lemmas.getElem_toVector]
  unfold copySlice
  show (update Update.Op.set 0 src srcMap dst dstMap hdst)[(⟨idx, hidx⟩ : Fin m)] = _
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Internal.getElem_update]
  split
  · simp only [HTuple.Lemmas.getElem_leaf, Tensor.Lemmas.getElem_toVector]
    rfl
  · rw [Tensor.Lemmas.getElem_toVector]
    rfl

end NumLean.KernelLang.Ops.Internal
