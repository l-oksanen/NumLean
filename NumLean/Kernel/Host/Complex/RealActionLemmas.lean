/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Complex.RealAction
public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Complex.ReprLemmas
public import NumLean.Kernel.Run.LaunchLemmas
public import NumLean.Storage.Buffer.BuildLemmas

/-!
# The real action on `Complex64` tensors by launches: the theorems

* `KernelLang.Lemmas.getElem_evalTensorAt_store`: the entry of the reference semantics of a store kernel over one axis;
* `Complex64.Lemmas.getElem_scalFlat`, `getElem_axpyFlat`: **the entries of the launches**, `a * y[j]` and `y[j] + a * x[j]` (not
  fused), from what a work item stores (`Complex/Lib/RealActionLemmas.lean`);
* **`Complex64.Lemmas.realScalK_eq`, `realAxpyK_eq`**: the kernels on the flat storage are NumLean's loops
  `Tensor.Internal.realScal`, `realAxpy`, bit for bit; `realScalCode_eq`, `realAxpyCode_eq`: the code with the
  size dispatch is `Complex64.realScal`, `realAxpy`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- An entry of the reference semantics of a store kernel over one axis of `n` work items: its specification
`StoreKernel.evalSeq`, from the contents of `init`. -/
theorem Lemmas.getElem_evalTensorAt_store {Rs : Type} [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] (k : StoreKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Nat) {m : Nat}
    (init : Tensor R (Fin m)) (i : Fin m) :
    (k.toKernel.evalTensorAt params ins [n] 0 init)[i]
      = k.evalSeq params (Ins.views k.sig.bufs ins) n m (initFn init) i.val := by
  unfold StoreKernel.evalSeq
  rw [Kernel.Lemmas.getElem_evalTensorAt]
  exact congrArg (fun l => Stores.run m l (initFn init) i.val)
    (StoreKernel.Lemmas.outStores_toKernel k params (Ins.views k.sig.bufs ins) (n : Grid))

end NumLean.KernelLang

namespace NumLean.Complex64

open NumLean.Tensor NumLean.KernelLang
variable {X : Type u} {I : Type v} {nX nI : Nat}
  [HasDefaultFlatRepr X (Buffer Complex64)] [HasFlatRepr X (Buffer Complex64) nX] [IndexType I nI]

/-- **The entries of the launch of `scalFlatS`**: `a * y[j]`. -/
theorem Lemmas.getElem_scalFlat {m : Nat} (a : Float64) (y : Float64^[m]) (j : Fin m) :
    (scalFlat a y)[j] = a * y[j] := by
  refine (congrArg (fun t : Float64^[m] => t[j]) (StoreKernel.Lemmas.runOperands_eq ..)).trans ?_
  refine (KernelLang.Lemmas.getElem_evalTensorAt_store scalFlatS (a, ()) (AnyBuf.ofTensor y, ()) m y j).trans ?_
  have hd := KernelLang.Lemmas.scalFlatS_destAt a (AnyBuf.ofTensor y).view m j.val 0
  have hv := KernelLang.Lemmas.scalFlatS_valAt a (AnyBuf.ofTensor y).view m j.val 0
  have key := StoreKernel.Lemmas.evalSeq_dest scalFlatS (a, ()) ((AnyBuf.ofTensor y).view, ()) m m
    (KernelLang.Lemmas.scalFlatS_independent a _ m m) (initFn y) (i := j.val) (s := 0) j.isLt
    (by rw [KernelLang.Lemmas.scalFlatS_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv, AnyBuf.Lemmas.read_ofTensor] at key
  exact key

/-- **The entries of the launch of `axpyFlatS`**: `y[j] + a * x[j]`, not fused. -/
theorem Lemmas.getElem_axpyFlat {m : Nat} (a : Float64) (y x : Float64^[m]) (j : Fin m) :
    (axpyFlat a y x)[j] = y[j] + a * x[j] := by
  refine (congrArg (fun t : Float64^[m] => t[j]) (StoreKernel.Lemmas.runOperands_eq ..)).trans ?_
  refine (KernelLang.Lemmas.getElem_evalTensorAt_store axpyFlatS (a, ()) (AnyBuf.ofTensor y, (AnyBuf.ofTensor x, ())) m y
    j).trans ?_
  have hd := KernelLang.Lemmas.axpyFlatS_destAt a (AnyBuf.ofTensor y).view (AnyBuf.ofTensor x).view m j.val 0
  have hv := KernelLang.Lemmas.axpyFlatS_valAt a (AnyBuf.ofTensor y).view (AnyBuf.ofTensor x).view m j.val 0
  have key := StoreKernel.Lemmas.evalSeq_dest axpyFlatS (a, ())
    ((AnyBuf.ofTensor y).view, ((AnyBuf.ofTensor x).view, ())) m m
    (KernelLang.Lemmas.axpyFlatS_independent a _ _ m m) (initFn y) (i := j.val) (s := 0) j.isLt
    (by rw [KernelLang.Lemmas.axpyFlatS_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv, AnyBuf.Lemmas.read_ofTensor, AnyBuf.Lemmas.read_ofTensor] at key
  exact key

/-- The complex elements of the tensor of complex elements `c` are `c`. -/
theorem Lemmas.elems_ofElems (c : Tensor Complex64 (Fin (nI * nX))) : elems (ofElems (X := X) (I := I) c) = c := rfl

/-- A tensor is its complex elements. -/
theorem Lemmas.elems_inj {x y : Tensor X I} (h : elems x = elems y) : x = y := by
  rcases x with ⟨dx, hx⟩
  rcases y with ⟨dy, hy⟩
  have := congrArg Tensor.data h
  simp only [elems] at this
  subst this
  rfl

/-- The complex element `j` of a tensor is the element `j` of its storage. -/
theorem Lemmas.getElem_elems (x : Tensor X I) (j : Fin (nI * nX)) (h : j.val < x.data.size) :
    (elems x)[j] = x.data.get j.val h := by
  exact Cx.Lemmas.getElem_eq_get (elems x) j h

/-- **The kernel is the real scaling**: `realScalK a x` is NumLean's loop `Tensor.Internal.realScal a x` (the
logical body of `Complex64.realScal`), bit for bit. -/
theorem Lemmas.realScalK_eq (a : Float64) (x : Tensor X I) : realScalK a x = Tensor.Internal.realScal a x := by
  apply Lemmas.elems_inj
  ext j
  rw [realScalK, Lemmas.elems_ofElems, Cx.Lemmas.getElem_ofFlatPairs, Lemmas.getElem_scalFlat,
    Lemmas.getElem_scalFlat, Cx.Lemmas.getElem_flatPairs_re, Cx.Lemmas.getElem_flatPairs_im]
  have hj : j.val < x.data.size := Nat.lt_of_lt_of_eq j.isLt (by rw [← x.size_data]; rfl)
  have hj' : j.val < (Tensor.Internal.realScal a x).data.size :=
    Nat.lt_of_lt_of_eq j.isLt (by rw [← (Tensor.Internal.realScal a x).size_data]; rfl)
  rw [Lemmas.getElem_elems _ j hj', Lemmas.getElem_elems _ j hj]
  simp only [Tensor.Internal.realScal, Buffer.Lemmas.get_mapInPlace, Cx.ofPair, Cx.Lemmas.re_mk, Cx.Lemmas.im_mk]

/-- **The kernel is the real axpy**: `realAxpyK a x y` is NumLean's loop `Tensor.Internal.realAxpy a x y` (the
logical body of `Complex64.realAxpy`), bit for bit: the kernel is not fused. -/
theorem Lemmas.realAxpyK_eq (a : Float64) (x y : Tensor X I) : realAxpyK a x y = Tensor.Internal.realAxpy a x y := by
  apply Lemmas.elems_inj
  ext j
  rw [realAxpyK, Lemmas.elems_ofElems, Cx.Lemmas.getElem_ofFlatPairs, Lemmas.getElem_axpyFlat,
    Lemmas.getElem_axpyFlat, Cx.Lemmas.getElem_flatPairs_re, Cx.Lemmas.getElem_flatPairs_im,
    Cx.Lemmas.getElem_flatPairs_re, Cx.Lemmas.getElem_flatPairs_im]
  have hx : j.val < x.data.size := Nat.lt_of_lt_of_eq j.isLt (by rw [← x.size_data]; rfl)
  have hy : j.val < y.data.size := Nat.lt_of_lt_of_eq j.isLt (by rw [← y.size_data]; rfl)
  have hj' : j.val < (Tensor.Internal.realAxpy a x y).data.size :=
    Nat.lt_of_lt_of_eq j.isLt (by rw [← (Tensor.Internal.realAxpy a x y).size_data]; rfl)
  rw [Lemmas.getElem_elems _ j hj', Lemmas.getElem_elems _ j hx, Lemmas.getElem_elems _ j hy]
  simp only [Tensor.Internal.realAxpy, Buffer.Lemmas.get_zipWithInPlace, Cx.ofPair, Cx.Lemmas.re_mk,
    Cx.Lemmas.im_mk]
/-- **The code of `realScal` is `realScal`**: below the threshold NumLean's loop, which is the logical body;
from it on the kernel (`Lemmas.realScalK_eq`). -/
theorem Lemmas.realScalCode_eq (a : Float64) (x : Tensor X I) : realScalCode a x = realScal a x := by
  unfold realScalCode realScal
  split
  · rfl
  · exact Lemmas.realScalK_eq a x

/-- **The code of `realAxpy` is `realAxpy`** (`Lemmas.realAxpyK_eq`). -/
theorem Lemmas.realAxpyCode_eq (a : Float64) (x y : Tensor X I) : realAxpyCode a x y = realAxpy a x y := by
  unfold realAxpyCode realAxpy
  split
  · rfl
  · exact Lemmas.realAxpyK_eq a x y

end NumLean.Complex64
