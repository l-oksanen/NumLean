/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.InPlaceLemmas
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# The launch of a store kernel computes its specification

In the namespace `StoreKernel.Lemmas`, in every model and on every backend, for every kernel object `K` the
launch is given:

* `getElem_run`, `getElem_runNew`: the scalar `i` of `StoreKernel.run` (of `StoreKernel.runNew`) is the scalar `i`
  of `StoreKernel.evalSeq` from the initial contents (from zeros; `runNew_eq_run`);
* `getElem_runInPlace`: the scalar `i` of an update in place is the scalar `i` of the specification from the
  contents of the buffer before the launch;
* `getFlat_runInPlaceArr`: **the scalar `c` of the element `i` of an update in place of a tensor of small
  arrays** is the scalar `s.numel * i + c` of the specification from the flat storage of the buffer before the
  launch; `getElem_runInPlaceArr_dest`: the element at the destination of a slot is the value of the slot;
  `getElem_runInPlaceArr_other`: an element that is no destination keeps its contents.

A proof about a store kernel is therefore about `countAt`, `destAt` and `valAt`, and never looks at the kernel
underneath.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The contents of a tensor at a position inside it. -/
theorem Lemmas.initFn_fin {m : Nat} (y : Tensor R (Fin m)) (j : Fin m) : initFn y j.val = y[j] := by
  simp only [initFn, j.isLt, ↓reduceDIte]

variable [KernelOps R]

namespace StoreKernel.Lemmas

variable {out : Ty} {P : Option Ty}

/-- **The launch of a store kernel is its specification**: the scalars of the output after the stores of the
work items in order, from the initial contents. -/
theorem getElem_run (k : StoreKernel out P) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) {K : Kernel}
    {hK : K = k.toKernel} (i : Fin m) :
    (k.run params ins n init h K hK)[i] = k.evalSeq params (Ins.views k.sig.bufs ins) n m (initFn init) i.val := by
  unfold StoreKernel.run StoreKernel.evalSeq
  rw [Kernel.Lemmas.run_eq, Kernel.Lemmas.getElem_evalTensor, outStores_toKernel]

/-- **The launch of a store kernel into a fresh output is its launch from the tensor of zeros.** -/
theorem runNew_eq_run (k : StoreKernel out P) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) {K : Kernel} {hK : K = k.toKernel} :
    k.runNew params ins n m h K hK = k.run params ins n (Tensor.replicate 0) h K hK :=
  Kernel.Lemmas.runNew_eq_run k.toKernel params ins n.dims m _

/-- **The launch of a store kernel into a fresh output is its specification from zeros**: the output after the
stores of the work items in order, where a scalar that nobody stores to is zero. -/
theorem getElem_runNew (k : StoreKernel out P) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) {K : Kernel} {hK : K = k.toKernel}
    (i : Fin m) :
    (k.runNew params ins n m h K hK)[i] = k.evalSeq params (Ins.views k.sig.bufs ins) n m (fun _ => 0) i.val := by
  rw [runNew_eq_run, getElem_run, NumLean.KernelLang.Lemmas.initFn_replicate_zero]

/-- **An update in place is the specification** from the contents of the buffer before the launch. -/
theorem getElem_runInPlace (k : StoreKernel out P) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) {K : Kernel}
    {hK : K = k.toKernel} (i : Fin (ins.get j).size) :
    (k.runInPlace params ins n j h hs K hK)[i]
      = k.evalSeq params (Ins.views k.sig.bufs ins) n (ins.get j).size (initFn (ins.get j).tensor) i.val := by
  unfold StoreKernel.runInPlace StoreKernel.evalSeq
  rw [Kernel.Lemmas.runInPlace_eq, Kernel.Lemmas.getElem_evalTensor, outStores_toKernel]

section Arr

variable {r : Rank} {s : Shape r} (k : StoreKernel (.arr s) P) (params : Env R k.sig.params)
  (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs (.arr s))
  (h : k.Independent params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel))
  (hs : k.InPlaceW params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel) s.numel j.idx)
  {K : Kernel} {hK : K = k.toKernel}

/-- **A scalar of an element of an update in place of a tensor of small arrays is the specification** from the
flat storage of the buffer before the launch, at the scalar `s.numel * i + c`. -/
theorem getFlat_runInPlaceArr (i : Fin (ins.get j).size) (c : Fin s.numel) :
    SmallTensor.getFlat (k.runInPlaceArr params ins n j h hs K hK)[i] c
      = k.evalSeq params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel) (initFn (ins.get j).flat)
          (s.numel * i.val + c.val) := by
  unfold StoreKernel.runInPlaceArr StoreKernel.evalSeq
  refine (Kernel.Lemmas.getFlat_runInPlaceArr k.toKernel params ins n.dims j _ _ i c).trans ?_
  rw [outStores_toKernel]

/-- **The element at the destination of a slot is the value of the slot**: after an update in place, the
element `i` that the slot `s₀` of the work item `g` stores to is `valAt g s₀`. -/
theorem getElem_runInPlaceArr_dest (g s₀ : Nat) (hg : g < n.n)
    (hs₀ : s₀ < k.countAt params (Ins.views k.sig.bufs ins) n g) (i : Fin (ins.get j).size)
    (hi : k.destAt params (Ins.views k.sig.bufs ins) n g s₀ = (i.val : Int)) :
    (k.runInPlaceArr params ins n j h hs K hK)[i] = k.valAt params (Ins.views k.sig.bufs ins) n g s₀ := by
  apply NumLean.KernelLang.Lemmas.SmallTensor.ext_flat
  intro c
  rw [getFlat_runInPlaceArr]
  have hin : Stores.InB ((ins.get j).size * s.numel)
      (((Ty.arr s).outWidth : Int) * k.destAt params (Ins.views k.sig.bufs ins) n g s₀ + (c.val : Int)) := by
    rw [hi]
    refine ⟨by positivity, ?_⟩
    show ((s.numel : Nat) : Int) * (i.val : Int) + (c.val : Int) < (((ins.get j).size * s.numel : Nat) : Int)
    exact_mod_cast NumLean.KernelLang.Lemmas.scalarPos_lt i.isLt c.isLt
  have key := evalSeq_destW k params (Ins.views k.sig.bufs ins) n _ h (initFn (ins.get j).flat) hg hs₀ c.isLt hin
  have e : (((Ty.arr s).outWidth : Int) * k.destAt params (Ins.views k.sig.bufs ins) n g s₀ + (c.val : Int)).toNat
      = s.numel * i.val + c.val := by
    rw [hi]
    show (((s.numel : Nat) : Int) * (i.val : Int) + (c.val : Int)).toNat = _
    omega
  rw [e] at key
  rw [key]
  simp [Ty.scalar]

/-- **An element that is no destination keeps its contents.** -/
theorem getElem_runInPlaceArr_other (i : Fin (ins.get j).size)
    (hno : ∀ g s₀, g < n.n → s₀ < k.countAt params (Ins.views k.sig.bufs ins) n g →
      k.destAt params (Ins.views k.sig.bufs ins) n g s₀ ≠ (i.val : Int)) :
    (k.runInPlaceArr params ins n j h hs K hK)[i] = (ins.get j).arrTensor[i] := by
  apply NumLean.KernelLang.Lemmas.SmallTensor.ext_flat
  intro c
  rw [getFlat_runInPlaceArr, evalSeq_untouchedW]
  · unfold initFn
    split
    · exact (NumLean.KernelLang.Lemmas.getFlat_getElem_ofFlat (ins.get j).flat i c).symm
    · exact absurd (NumLean.KernelLang.Lemmas.scalarPos_lt i.isLt c.isLt) ‹_›
  · intro g s₀ c' hg hs₀ hc' he
    have he' : ((s.numel : Nat) : Int) * k.destAt params (Ins.views k.sig.bufs ins) n g s₀ + (c' : Int)
        = ((s.numel : Nat) : Int) * (i.val : Int) + (c.val : Int) :=
      he.trans (by push_cast; rfl)
    exact hno g s₀ hg hs₀ (scalar_dest_inj hc' c.isLt he').1

end Arr

end StoreKernel.Lemmas

end NumLean.KernelLang
