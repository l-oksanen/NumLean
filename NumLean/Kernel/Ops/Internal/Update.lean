module

public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.Internal.Axpy
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# `tensorScal`, `tensorMul` and `tensorAxpySelf` through NumLean's layouts of any rank: the proofs

The reference forms and the proofs of the theorems of `Ops/UpdateLemmas.lean`.

* `scalRef`, `mulRef`, `axpySelfRef`: **the reference forms** of `scal`, `mul` and `axpySelf`: `scalRef` the launch
  of `scalN` on the grid and the integers named by the functions of the layout; `mulRef` is `updateRef .mul`;
  `axpySelfRef` the source gathered first and `scatterOp .axpy` (it does not use the disjointness of the layouts);
* `Internal.getElem_scatterOp_dest`, `getElem_scatterOp_other`, `getElem_scatterOp`: every entry of `scatterOp`,
  in every model;
* `Ops.Internal.mul_eq`, `scalWith_eq`, `scal_eq`, `axpySelf_eq`: `mul`, `scal` and `axpySelf` are their reference
  forms, in every model;
* `Ops.Internal.getElem_mulRef…`, `getElem_scal…`, `getElem_axpySelfRef`: their entries, in every model;
* `Ops.Internal.scalRef_eq_tensorScal`, `mulRef_eq_tensorMul`, `axpySelfRef_eq_tensorAxpySelf`: over `ℝ` they are
  NumLean's.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`xs[xmap t] := a * xs[xmap t]`**: what NumLean's `tensorScal` takes. One launch of `scalN` on the grid and the
integers named by the functions of the layout. -/
def scalRef {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) : R^[n] :=
  (scalN (Layout.grid1 xmap).dims.length).runInPlace (K := scalN.built _) (a, Env.ints (Layout.ints0 xmap) _)
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here
    (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (Update.Lemmas.scalN_inPlace _ a _ _ _ n)

/-- **`ys[ymap t] := ys[ymap t] * xs[xmap t]`**: what NumLean's `tensorMul` takes. One launch of `updN .mul` over
the normalised axes of the shape for both layouts (`updateRef`): the operand is read through its layout. -/
def mulRef {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) : R^[m] :=
  updateRef .mul 0 xs xmap ys ymap hy

/-- **`C[cmap t] := op.eval c C[cmap t] P[t]`**: one launch of `updN op r true` on the grid and the integers named
by the functions of the layout. What `scatterOp` is (`Internal.scatterOp_eq`). -/
def scatterOpRef {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  (updN op (Layout.grid1 cmap).dims.length true).runInPlace (K := updN.built op _ true)
    (c, Env.ints (Layout.ints0 cmap) _) (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
    (Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn)

/-- **`data[dst t] := a * data[src t] + data[dst t]`**: what NumLean's `tensorAxpySelf` takes. The source is
gathered first: the update reads the old contents (the disjointness of the layouts is not used). -/
def axpySelfRef {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) : R^[n] :=
  scatterOp .axpy a (Layout.gather data srcMap) data dstMap hd

end NumLean.KernelLang.Ops

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The launch of `updN op r true` on a grid and a list of integers is `scatterOpRef`, for every table of compiled
code and every team. -/
theorem scatterOpWith_eq_ref {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) (F : Host.Family (fun r => (updN op r true).toKernel) R)
    (team : Nat) :
    scatterOpWith op c P C cmap hc g hg l hl F team = scatterOpRef op c P C cmap hc := by
  subst hg
  unfold scatterOpWith scatterOpRef
  refine (Host.Family.Lemmas.runInPlaceStoreKernelOr_eq (fam := fun r => updN op r true) F _ _ _ _ _ _ _).trans ?_
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn)

/-- **`scatterOp` is `scatterOpRef` for every table of compiled code and every team.** -/
theorem scatterOp_eq_ref {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (F : Host.Family (fun r => (updN op r true).toKernel) R)
    (team : Nat) : scatterOp op c P C cmap hc F team = scatterOpRef op c P C cmap hc :=
  scatterOpWith_eq_ref op c P C cmap hc _ rfl _ rfl F team

/-- **`scatterOp` is `scatterOpRef`**: the same launch, in every model and on every backend. -/
theorem scatterOp_eq {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : scatterOp op c P C cmap hc = scatterOpRef op c P C cmap hc :=
  scatterOp_eq_ref op c P C cmap hc _ _

/-- **The entry of `scatterOp` at the position of the work item `i`.** -/
theorem getElem_scatterOp_dest {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : Fin shape.numel) (j : Fin cn)
    (hj : (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scatterOp op c P C cmap hc)[j] = op.eval c C[j] P[i] := by
  have hpos := Layout.Lemmas.posN_ints0 cmap i.val i.isLt
  rw [hj] at hpos
  rw [scatterOp_eq]
  unfold scatterOpRef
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
  rw [scatterOp_eq]
  unfold scatterOpRef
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

/-- **The entry of `mulRef` at the position of the work item `i`.** -/
theorem getElem_mulRef_dest {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : Nat) (hi : i < shape.numel) (j : Fin m) (k : Fin n)
    (hj : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = j.val)
    (hk : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar = k.val) :
    (mulRef xs xmap ys ymap hymap)[j] = ys[j] * xs[k] :=
  getElem_updateRef_dest .mul 0 xs xmap ys ymap hymap i hi j k hj hk

open Classical in
/-- **Every entry of `mulRef`, in the form of NumLean's `getElem_tensorMul`**: inside the range of the destination
layout `ys[idx] * xs[xmap t]` for the index `t` that goes to `idx`, outside it `ys[idx]`. -/
theorem getElem_mulRef {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (mulRef xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] * (xs[xmap (ymap.rangeNatInv idx hi).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (ymap.rangeNatInv idx hi).isLt))
    else
      ys[idx] :=
  getElem_updateRef .mul 0 xs xmap ys ymap hymap idx hidx

/-- **`mul` is `mulRef`**: the same launch, in every model and on every backend. -/
theorem mul_eq {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) : mul xs xmap ys ymap hy = mulRef xs xmap ys ymap hy :=
  update_eq .mul 0 xs xmap ys ymap hy

/-- The launch of `scalN` on a grid and a list of integers is `scalRef`, for every table of compiled code and
every team. -/
theorem scalWith_eq_ref {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 xmap)
    (F : Host.Family (fun r => (scalN r).toKernel) R) (team : Nat) :
    scalWith a xs xmap hx g hg l hl F team = scalRef a xs xmap hx := by
  subst hg
  unfold scalWith scalRef
  refine (Host.Family.Lemmas.runInPlaceStoreKernelOr_eq (fam := scalN) F _ _ _ _ _ _ _).trans ?_
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (Update.Lemmas.scalN_inPlace _ a _ _ _ n)

/-- **`scal` is `scalRef` for every table of compiled code and every team**: compiled or launched by the backend,
on one thread or several, the same tensor. -/
theorem scal_eq_ref {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (F : Host.Family (fun r => (scalN r).toKernel) R) (team : Nat) :
    scal a xs xmap hx F team = scalRef a xs xmap hx := by
  unfold scal
  split
  · split <;> exact scalWith_eq_ref a xs _ _ _ _ _ _ _ _
  · exact scalWith_eq_ref a xs _ _ _ rfl _ rfl _ _

/-- The launch of `scalN` on a grid and a list of integers is `scalRef`. -/
theorem scalWith_eq {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) :
    scalWith a xs xmap hx g hg l hl = scalRef a xs xmap hx :=
  scalWith_eq_ref a xs xmap hx g hg l hl _ _

/-- **`scal` is `scalRef`**: the same launch, in every model and on every backend. -/
theorem scal_eq {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scal a xs xmap hx = scalRef a xs xmap hx :=
  scal_eq_ref a xs xmap hx _ _

/-- **The entry of `scal` at the position of the work item `i`.** -/
theorem getElem_scal_dest {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scal a xs xmap hx)[j] = a * xs[j] := by
  have hpos := Layout.Lemmas.posN_ints0 xmap i.val i.isLt
  rw [hj] at hpos
  rw [scal_eq]
  unfold scalRef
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
  rw [scal_eq]
  unfold scalRef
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

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

open Classical in
/-- **Over `ℝ`, `scalRef` is NumLean's `tensorScal`.** -/
theorem scalRef_eq_tensorScal {n : Nat} (a : ℝ) (xs : ℝ^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scalRef a xs xmap hx = TensorRingOps.tensorScal (Ks := Rs) a xs xmap hx := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [← scal_eq, Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_scal,
    TensorRingOps.getElem_tensorScal]
  split <;> rfl

open Classical in
/-- **Over `ℝ`, `mulRef` is NumLean's `tensorMul`.** -/
theorem mulRef_eq_tensorMul {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) :
    mulRef xs xmap ys ymap hy = TensorRingOps.tensorMul (Ks := Rs) xs xmap ys ymap hy := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_mulRef,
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
