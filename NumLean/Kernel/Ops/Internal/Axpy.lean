module

public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# Updates through two of NumLean's layouts, `tensorAxpy` and `tensorAxpySelf`: the proofs

The theorems about `update`, `axpy` and `axpySelf` (`Ops/Axpy.lean`), in the namespace `Ops.Internal`;
`Ops/AxpyLemmas.lean` states the ones to use in `Ops.Lemmas`.

* `updateRef`: **the reference form of `update`**, the launch of `updN op` on the grid and the integers named by
  the functions of the layouts (`axpyGrid`, `axpyInts`); `updateWith_eq`, `update_eq`: `update` is `updateRef`, the
  same launch;
* `getElem_updateRef_dest`, `getElem_updateRef_other`, `getElem_updateRef`: every entry of `updateRef`, in every
  model: `op.eval c ys[idx] xs[xmap t]` for the index `t` that goes to `idx`, `ys[idx]` outside the destination;
* `axpyRef`: the reference form of `axpy` (`updateRef .axpy`); `axpy_eq`; `getElem_axpyRef_dest`,
  `getElem_axpyRef`: its entries, in the form of NumLean's `getElem_tensorAxpy` with the fused product;
  `axpyRef_eq_tensorAxpy`, `axpyRef_eq_tensorAxpy_real`: it is NumLean's `tensorAxpy` whenever the fused product
  is `y + a * x`, and over `ℝ`;
* `getElem_axpySelf_dest`, `getElem_axpySelf_other`, `getElem_axpySelf`: every entry of `axpySelf`, in every
  model, in the form of NumLean's `getElem_tensorAxpySelf` with the fused product.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`ys[ymap t] := op.eval c ys[ymap t] xs[xmap t]` through two layouts of any shape**, in place: one launch of
`updN op` over the axes of the shape, on the grid and the integers named by the functions of the layouts. -/
def updateRef {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  (updN op (axpyGrid xmap ymap).dims.length).runInPlace (K := updN.built op _)
    (c, Env.ints (axpyInts xmap ymap) _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here
    (Update.Lemmas.updN_independent op _ c _ _ _ _ m (Lemmas.axpy_posY_inj xmap ymap hymap))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ m)

/-- **`y := a x + y` through two layouts of any shape**, in place: what NumLean's `tensorAxpy` takes. One launch
over the axes of the shape. -/
def axpyRef {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : R^[m] :=
  updateRef .axpy a xs xmap ys ymap hymap

end NumLean.KernelLang.Ops

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### `update` is `updateRef` -/

/-- An update in place of a store kernel on equal parameters. -/
theorem runInPlace_congrD (k : StoreKernel) {p p' : Env R k.sig.params} (hp : p = p')
    (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent p (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace p (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx)
    (h' : k.Independent p' (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs' : k.InPlace p' (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) {K : Kernel} {hK : K = k.toKernel} :
    k.runInPlace p ins n j h hs K hK = k.runInPlace p' ins n j h' hs' K hK := by
  subst hp
  rfl

/-- The launch of `updN op` on a grid and a list of integers is `updateRef`, for every table of compiled code and
every team. -/
theorem updateWith_eq_ref {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) (F : Host.Family (fun r => (updN op r).toKernel) R)
    (team : Nat) :
    updateWith op c xs xmap ys ymap hymap g hg l hl F team = updateRef op c xs xmap ys ymap hymap := by
  subst hg
  unfold updateWith updateRef
  refine (Host.Family.Lemmas.runInPlaceStoreKernelOr_eq (fam := updN op) F _ _ _ _ _ _ _).trans ?_
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.updN_independent op _ c _ _ _ _ m (axpy_posY_inj xmap ymap hymap))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ m)

/-- **`update` is `updateRef` for every table of compiled code and every team**: compiled or launched by the
backend, on one thread or several, the same tensor. -/
theorem update_eq_ref {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (F : Host.Family (fun r => (updN op r).toKernel) R)
    (team : Nat) :
    update op c xs xmap ys ymap hymap F team = updateRef op c xs xmap ys ymap hymap := by
  unfold update
  split
  · split <;> exact updateWith_eq_ref op c xs _ ys _ _ _ _ _ _ _ _
  · exact updateWith_eq_ref op c xs _ ys _ _ _ rfl _ rfl _ _

/-- The launch of `updN op` on a grid and a list of integers is `updateRef`. -/
theorem updateWith_eq {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) :
    updateWith op c xs xmap ys ymap hymap g hg l hl = updateRef op c xs xmap ys ymap hymap :=
  updateWith_eq_ref op c xs xmap ys ymap hymap g hg l hl _ _

/-- **`update` is `updateRef`**: the same launch, in every model and on every backend. -/
theorem update_eq {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    update op c xs xmap ys ymap hymap = updateRef op c xs xmap ys ymap hymap :=
  update_eq_ref op c xs xmap ys ymap hymap _ _

/-- **`axpy` is `axpyRef`**: the same launch, in every model and on every backend. -/
theorem axpy_eq {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpy a xs xmap ys ymap hymap = axpyRef a xs xmap ys ymap hymap :=
  update_eq .axpy a xs xmap ys ymap hymap

/-! ### The entries of `updateRef` -/

/-- **The entry of `updateRef` at the position of the work item `i`.** -/
theorem getElem_updateRef_dest {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < shape.numel) (j : Fin m)
    (k : Fin n) (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (updateRef op c xs xmap ys ymap hymap)[j] = op.eval c ys[j] xs[k] := by
  unfold updateRef
  refine (StoreKernel.Lemmas.getElem_runInPlace (updN op (axpyGrid xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.updN_destAt (rm := false) op (axpyGrid xmap ymap).dims.length c (axpyInts xmap ymap)
    (AnyBuf.ofTensor ys).view (AnyBuf.ofTensor xs).view (axpyGrid xmap ymap) i 0
  have hv := Update.Lemmas.updN_valAt (rm := false) op (axpyGrid xmap ymap).dims.length c (axpyInts xmap ymap)
    (AnyBuf.ofTensor ys).view (AnyBuf.ofTensor xs).view (axpyGrid xmap ymap) i 0
  simp only [updN.yB, updN.xAt] at hd hv
  rw [axpy_posY xmap ymap i hi, hj] at hd
  rw [axpy_posY xmap ymap i hi, axpy_posX xmap ymap i hi, hj, hk, AnyBuf.Lemmas.read_ofTensor,
    AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (updN op (axpyGrid xmap ymap).dims.length)
    (c, Env.ints (axpyInts xmap ymap) _) ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ()))
    (axpyGrid xmap ymap) m
    (Update.Lemmas.updN_independent op _ c _ _ _ _ m (axpy_posY_inj xmap ymap hymap)) (initFn ys) (i := i)
    (s := 0) hi (by rw [Update.Lemmas.updN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `updateRef` outside the destination layout is the entry of `ys`.** -/
theorem getElem_updateRef_other {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (j : Fin m)
    (hno : ∀ (i : Nat) (hi : i < shape.numel),
      (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar ≠ j.val) :
    (updateRef op c xs xmap ys ymap hymap)[j] = ys[j] := by
  unfold updateRef
  refine (StoreKernel.Lemmas.getElem_runInPlace (updN op (axpyGrid xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (updN op (axpyGrid xmap ymap).dims.length)
    (c, Env.ints (axpyInts xmap ymap) _) ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ()))
    (axpyGrid xmap ymap) m (initFn ys) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin ys j)
  rw [Update.Lemmas.updN_destAt]
  simp only [updN.yB]
  rw [axpy_posY xmap ymap i hi]
  intro h
  exact hno i hi (by exact_mod_cast h)

open Classical in
/-- **Every entry of `updateRef`**: inside the range of the destination layout `op.eval c ys[idx] xs[xmap t]` for
the index `t` that goes to `idx`, outside it `ys[idx]`. -/
theorem getElem_updateRef {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (updateRef op c xs xmap ys ymap hymap)[idx]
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
    exact getElem_updateRef_dest op c xs xmap ys ymap hymap _ (IndexType.toFin (ymap.rangeNatInv idx hi)).isLt
      ⟨idx, hidx⟩ ⟨(xmap.eval (ymap.rangeNatInv idx hi).val).toScalar,
        FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (ymap.rangeNatInv idx hi).isLt⟩ hsp' hx
  · rename_i hi
    refine getElem_updateRef_other op c xs xmap ys ymap hymap ⟨idx, hidx⟩ fun i hil he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i, hil⟩, he⟩

/-! ### The entries of `axpyRef` -/

/-- **The entry of `axpyRef` at the position of the work item `i`.** -/
theorem getElem_axpyRef_dest {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < shape.numel) (j : Fin m) (k : Fin n)
    (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (axpyRef a xs xmap ys ymap hymap)[j] = ROps.fma a xs[k] ys[j] :=
  getElem_updateRef_dest .axpy a xs xmap ys ymap hymap i hi j k hj hk

open Classical in
/-- **Every entry of `axpyRef`, in the form of NumLean's `getElem_tensorAxpy`**: inside the range of the destination
layout the fused `a * xs[xmap t] + ys[idx]` for the index `t` that goes to `idx`, outside it `ys[idx]`. -/
theorem getElem_axpyRef {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (axpyRef a xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ROps.fma a (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (ymap.rangeNatInv idx hi).isLt)) ys[idx]
    else
      ys[idx] :=
  getElem_updateRef .axpy a xs xmap ys ymap hymap idx hidx

/-- **`axpyRef` is NumLean's `tensorAxpy`**, for layouts of any shape, whenever the fused product of the kernel
model is NumLean's `y + a * x` (over `ℝ`; on the floats once NumLean's update is fused too). -/
theorem axpyRef_eq_tensorAxpy [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    (hfma : ∀ a x y : R, ROps.fma a x y = y + a * x)
    {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpyRef a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_axpyRef,
    TensorRingOps.getElem_tensorAxpy]
  split
  · rw [hfma]
  · rfl

/-- **Over `ℝ`, `axpyRef` is NumLean's `tensorAxpy`**, for layouts of any shape. -/
theorem axpyRef_eq_tensorAxpy_real {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {n m : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    axpyRef a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy (Ks := Rs) a xs xmap ys ymap hymap :=
  axpyRef_eq_tensorAxpy (fun a x y => by show a * x + y = y + a * x; ring) a xs xmap ys ymap hymap

/-! ### The entries of `axpySelf` -/

/-- **The entry of `axpySelf` at the destination position of the work item `i`**: the fused
`a * data[src] + data[dst]`, both read in the tensor before the update. -/
theorem getElem_axpySelf_dest {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (i : Nat) (hi : i < shape.numel)
    (j k : Fin n) (hj : (dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (srcMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (axpySelf a data srcMap dstMap hd h)[j] = ROps.fma a data[k] data[j] := by
  unfold axpySelf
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

/-- **An entry of `axpySelf` outside the destination layout is the entry of `data`.** -/
theorem getElem_axpySelf_other {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (j : Fin n)
    (hno : ∀ (i : Nat) (hi : i < shape.numel),
      (dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar ≠ j.val) :
    (axpySelf a data srcMap dstMap hd h)[j] = data[j] := by
  unfold axpySelf
  refine (StoreKernel.Lemmas.getElem_runInPlace (axpySelfN (axpyGrid srcMap dstMap).dims.length) _
    (AnyBuf.ofTensor data, ()) (axpyGrid srcMap dstMap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (axpySelfN (axpyGrid srcMap dstMap).dims.length)
    (a, Env.ints (axpyInts srcMap dstMap) _) ((AnyBuf.ofTensor data).view, ()) (axpyGrid srcMap dstMap) n
    (initFn data) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin data j)
  rw [Update.Lemmas.axpySelfN_destAt, axpy_posY srcMap dstMap i hi]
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
