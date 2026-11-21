module

public import NumLean.Kernel.Run.InPlaceLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Run.StoreKernelT.Run
public import NumLean.Kernel.Run.StoreKernelTLemmas

/-!
# The launch of a store kernel of any element type computes its specification

In the namespace `StoreKernelT.Lemmas`, in every model and on every backend:

* `getElem_run`, `getElem_runNew`: the scalar `i` of `StoreKernelT.run` (of `StoreKernelT.runNew`) is the scalar
  `i` of `StoreKernelT.evalSeq` from the initial contents (from zeros; `runNew_eq_run`);
* `getFlat_runInPlaceArr`: **the scalar `c` of the element `i` of an update in place of a tensor of small
  arrays** is the scalar `s.numel * i + c` of the specification from the flat storage of the buffer before the
  launch;
* `getElem_runInPlaceArr_dest`: the element at the destination of a slot is the value of the slot;
* `getElem_runInPlaceArr_other`: an element that is no destination keeps its contents;
* `runWith_eq`, `runNewWith_eq`, `runInPlaceArrWith_eq` (`rfl`, `@[simp]`): a launch with the kernel built once
  is the launch;
* `StoreKernel.Lemmas.run_toT`: **the launch of a store kernel of reals is its launch as a store kernel of the
  element type `real`**.

A proof about a store kernel is therefore about `countAt`, `destAt` and `valAt`, and never looks at the kernel
underneath.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

namespace StoreKernelT.Lemmas

variable {out : Ty}

/-- **The launch of a store kernel is its specification**: the scalars of the output after the stores of the
work items in order, from the initial contents. -/
theorem getElem_run (k : StoreKernelT out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) (i : Fin m) :
    (k.run params ins n init h)[i] = k.evalSeq params (Ins.views k.sig.bufs ins) n m (initFn init) i.val := by
  unfold StoreKernelT.run Kernel.run StoreKernelT.evalSeq
  rw [KernelOps.run_eq, ← Kernel.Lemmas.evalTensorAt_zero, Kernel.Lemmas.getElem_evalTensorAt,
    StoreKernelT.Lemmas.outStores_toKernel]

/-- **The launch of a store kernel into a fresh output is its launch from the tensor of zeros.** -/
theorem runNew_eq_run (k : StoreKernelT out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    k.runNew params ins n m h = k.run params ins n (Tensor.replicate 0) h :=
  Kernel.Lemmas.runNew_eq_run k.toKernel params ins n.dims m _

/-- **The launch of a store kernel into a fresh output is its specification from zeros.** -/
theorem getElem_runNew (k : StoreKernelT out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) (i : Fin m) :
    (k.runNew params ins n m h)[i] = k.evalSeq params (Ins.views k.sig.bufs ins) n m (fun _ => 0) i.val := by
  rw [runNew_eq_run, getElem_run, NumLean.KernelLang.Lemmas.initFn_replicate_zero]

section Arr

variable {r : Rank} {s : Shape r} (k : StoreKernelT (.arr s)) (params : Env R k.sig.params)
  (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs (.arr s))
  (h : k.Independent params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel))
  (hs : k.InPlace params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel) j.idx)

/-- **A scalar of an element of an update in place of a tensor of small arrays is the specification** from the
flat storage of the buffer before the launch, at the scalar `s.numel * i + c`. -/
theorem getFlat_runInPlaceArr (i : Fin (ins.get j).size) (c : Fin s.numel) :
    SmallTensor.getFlat (k.runInPlaceArr params ins n j h hs)[i] c
      = k.evalSeq params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel) (initFn (ins.get j).flat)
          (s.numel * i.val + c.val) := by
  unfold StoreKernelT.runInPlaceArr StoreKernelT.evalSeq
  refine (Kernel.Lemmas.getFlat_runInPlaceArr k.toKernel params ins n.dims j _ _ i c).trans ?_
  rw [StoreKernelT.Lemmas.outStores_toKernel]

/-- **The element at the destination of a slot is the value of the slot**: after an update in place, the
element `i` that the slot `s₀` of the work item `g` stores to is `valAt g s₀`. -/
theorem getElem_runInPlaceArr_dest (g s₀ : Nat) (hg : g < n.n)
    (hs₀ : s₀ < k.countAt params (Ins.views k.sig.bufs ins) n g) (i : Fin (ins.get j).size)
    (hi : k.destAt params (Ins.views k.sig.bufs ins) n g s₀ = (i.val : Int)) :
    (k.runInPlaceArr params ins n j h hs)[i] = k.valAt params (Ins.views k.sig.bufs ins) n g s₀ := by
  apply NumLean.KernelLang.Lemmas.SmallTensor.ext_flat
  intro c
  rw [getFlat_runInPlaceArr]
  have hin : Stores.InB ((ins.get j).size * s.numel)
      (((Ty.arr s).outWidth : Int) * k.destAt params (Ins.views k.sig.bufs ins) n g s₀ + (c.val : Int)) := by
    rw [hi]
    refine ⟨by positivity, ?_⟩
    show ((s.numel : Nat) : Int) * (i.val : Int) + (c.val : Int) < (((ins.get j).size * s.numel : Nat) : Int)
    exact_mod_cast NumLean.KernelLang.Lemmas.scalarPos_lt i.isLt c.isLt
  have key := evalSeq_dest k params (Ins.views k.sig.bufs ins) n _ h (initFn (ins.get j).flat) hg hs₀ c.isLt hin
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
    (k.runInPlaceArr params ins n j h hs)[i] = (ins.get j).arrTensor[i] := by
  apply NumLean.KernelLang.Lemmas.SmallTensor.ext_flat
  intro c
  rw [getFlat_runInPlaceArr, evalSeq_untouched]
  · unfold initFn
    split
    · exact (NumLean.KernelLang.Lemmas.getFlat_getElem_ofFlat (ins.get j).flat i c).symm
    · exact absurd (NumLean.KernelLang.Lemmas.scalarPos_lt i.isLt c.isLt) ‹_›
  · intro g s₀ c' hg hs₀ hc' he
    have he' : ((s.numel : Nat) : Int) * k.destAt params (Ins.views k.sig.bufs ins) n g s₀ + (c' : Int)
        = ((s.numel : Nat) : Int) * (i.val : Int) + (c.val : Int) :=
      he.trans (by push_cast; rfl)
    exact hno g s₀ hg hs₀ (scalar_dest_inj hc' c.isLt he').1

/-- The update in place with the kernel built before is the update in place. -/
@[simp] theorem runInPlaceArrWith_eq (K : Kernel) (hK : K = k.toKernel) :
    k.runInPlaceArrWith K hK params ins n j h hs = k.runInPlaceArr params ins n j h hs := rfl

end Arr

/-- The launch with the kernel built before is the launch. -/
@[simp] theorem runWith_eq (k : StoreKernelT out) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    k.runWith K hK params ins n init h = k.run params ins n init h := rfl

/-- The launch into a fresh output with the kernel built before is the launch into a fresh output. -/
@[simp] theorem runNewWith_eq (k : StoreKernelT out) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (m : Nat)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    k.runNewWith K hK params ins n m h = k.runNew params ins n m h := rfl

end StoreKernelT.Lemmas

/-- **The launch of a store kernel of reals is its launch as a store kernel of the element type `real`.** -/
theorem StoreKernel.Lemmas.run_toT (k : StoreKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    k.toT.run params ins n init ((StoreKernel.Lemmas.independent_toT k params _ n m).mpr h)
      = k.run params ins n init h := by
  ext i
  rw [StoreKernelT.Lemmas.getElem_run, StoreKernel.Lemmas.getElem_run, StoreKernel.Lemmas.evalSeq_toT]

end NumLean.KernelLang
