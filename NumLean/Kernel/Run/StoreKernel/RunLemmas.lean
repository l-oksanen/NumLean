module

public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The launch of a store kernel computes its specification

`StoreKernel.Lemmas.getElem_run`, `getElem_runNew`, `getElem_runInPlace`: the entry `i` of `StoreKernel.run` (of
`StoreKernel.runNew`, from zeros: `runNew_eq_run`; of `StoreKernel.runInPlace`) is the entry `i` of `StoreKernel.evalSeq` from the initial contents (the contents of
the buffer before the launch), in every model and on every backend. A proof about a store kernel is therefore about
`countAt`, `destAt` and `valAt`, and never looks at the kernel underneath.

`StoreKernel.Lemmas.runWith_eq`, `runNewWith_eq`, `runInPlaceWith_eq` (`rfl`, `@[simp]`): a launch with the kernel
built once is the launch.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The contents of a tensor at a position inside it. -/
theorem Lemmas.initFn_fin {m : Nat} (y : Tensor R (Fin m)) (j : Fin m) : initFn y j.val = y[j] := by
  simp only [initFn, j.isLt, ↓reduceDIte]

/-- **The launch of a store kernel is its specification**: the output after the stores of the work items in
order, from the initial contents. -/
theorem StoreKernel.Lemmas.getElem_run [KernelOps R] (k : StoreKernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) (i : Fin m) :
    (k.run params ins n init h)[i] = k.evalSeq params (Ins.views k.sig.bufs ins) n m (initFn init) i.val := by
  unfold StoreKernel.run Kernel.run StoreKernel.evalSeq
  rw [KernelOps.run_eq, ← Kernel.Lemmas.evalTensorAt_zero, Kernel.Lemmas.getElem_evalTensorAt,
    StoreKernel.Lemmas.outStores_toKernel]

/-- **The launch of a store kernel into a fresh output is its launch from the tensor of zeros.** -/
theorem StoreKernel.Lemmas.runNew_eq_run [KernelOps R] (k : StoreKernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    k.runNew params ins n m h = k.run params ins n (Tensor.replicate 0) h :=
  Kernel.Lemmas.runNew_eq_run k.toKernel params ins n.dims m _

/-- **The launch of a store kernel into a fresh output is its specification from zeros**: the output after the
stores of the work items in order, where an element that nobody stores to is zero. -/
theorem StoreKernel.Lemmas.getElem_runNew [KernelOps R] (k : StoreKernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m)
    (i : Fin m) :
    (k.runNew params ins n m h)[i] = k.evalSeq params (Ins.views k.sig.bufs ins) n m (fun _ => 0) i.val := by
  rw [StoreKernel.Lemmas.runNew_eq_run, StoreKernel.Lemmas.getElem_run, Lemmas.initFn_replicate_zero]

/-- **An update in place is the specification** from the contents of the buffer before the launch. -/
theorem StoreKernel.Lemmas.getElem_runInPlace [KernelOps R] (k : StoreKernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) (i : Fin (ins.get j).size) :
    (k.runInPlace params ins n j h hs)[i]
      = k.evalSeq params (Ins.views k.sig.bufs ins) n (ins.get j).size (initFn (ins.get j).tensor) i.val := by
  unfold StoreKernel.runInPlace Kernel.runInPlace StoreKernel.evalSeq
  rw [KernelOps.runInPlace_eq, ← Kernel.Lemmas.evalTensorAt_zero, Kernel.Lemmas.getElem_evalTensorAt,
    StoreKernel.Lemmas.outStores_toKernel]

/-! ### Launches with the kernel built once -/

/-- The launch with the kernel built before is the launch. -/
@[simp] theorem StoreKernel.Lemmas.runWith_eq [KernelOps R] (k : StoreKernel) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    k.runWith K hK params ins n init h = k.run params ins n init h := rfl

/-- The launch into a fresh output with the kernel built before is the launch into a fresh output. -/
@[simp] theorem StoreKernel.Lemmas.runNewWith_eq [KernelOps R] (k : StoreKernel) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (m : Nat)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    k.runNewWith K hK params ins n m h = k.runNew params ins n m h := rfl

/-- The update in place with the kernel built before is the update in place. -/
@[simp] theorem StoreKernel.Lemmas.runInPlaceWith_eq [KernelOps R] (k : StoreKernel) (K : Kernel)
    (hK : K = k.toKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    (j : Var k.sig.bufs .real) (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    k.runInPlaceWith K hK params ins n j h hs = k.runInPlace params ins n j h hs := rfl

end NumLean.KernelLang
