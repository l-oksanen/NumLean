module

public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Run.StoreKernelP.Run

/-!
# The launch of a store kernel with a prelude computes its specification

`StoreKernelP.Lemmas.getElem_run`, `getElem_runInPlace`: the entry `i` of `StoreKernelP.run` (of
`StoreKernelP.runInPlace`) is the entry `i` of `StoreKernelP.evalSeq` from the initial contents (the contents of
the buffer before the launch), in every model and on every backend. A proof about such a kernel is therefore
about `countAt`, `destAt` and `valAt`, and never looks at the kernel underneath.

`StoreKernelP.Lemmas.runWith_eq`, `runInPlaceWith_eq` (`rfl`, `@[simp]`): a launch with the kernel built once is
the launch.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The launch of a store kernel with a prelude is its specification**: the output after the stores of the
work items in order, from the initial contents. -/
theorem StoreKernelP.Lemmas.getElem_run [KernelOps R] (k : StoreKernelP) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) (i : Fin m) :
    (k.run params ins n init h)[i] = k.evalSeq params (Ins.views k.sig.bufs ins) n m (initFn init) i.val := by
  unfold StoreKernelP.run Kernel.run StoreKernelP.evalSeq
  rw [KernelOps.run_eq, ← Kernel.Lemmas.evalTensorAt_zero, Kernel.Lemmas.getElem_evalTensorAt,
    StoreKernelP.Lemmas.outStores_toKernel]

/-- **An update in place is the specification** from the contents of the buffer before the launch. -/
theorem StoreKernelP.Lemmas.getElem_runInPlace [KernelOps R] (k : StoreKernelP) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) (i : Fin (ins.get j).size) :
    (k.runInPlace params ins n j h hs)[i]
      = k.evalSeq params (Ins.views k.sig.bufs ins) n (ins.get j).size (initFn (ins.get j).tensor) i.val := by
  unfold StoreKernelP.runInPlace Kernel.runInPlace StoreKernelP.evalSeq
  rw [KernelOps.runInPlace_eq, ← Kernel.Lemmas.evalTensorAt_zero, Kernel.Lemmas.getElem_evalTensorAt,
    StoreKernelP.Lemmas.outStores_toKernel]

/-- The launch with the kernel built before is the launch. -/
@[simp] theorem StoreKernelP.Lemmas.runWith_eq [KernelOps R] (k : StoreKernelP) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    k.runWith K hK params ins n init h = k.run params ins n init h := rfl

/-- The update in place with the kernel built before is the update in place. -/
@[simp] theorem StoreKernelP.Lemmas.runInPlaceWith_eq [KernelOps R] (k : StoreKernelP) (K : Kernel)
    (hK : K = k.toKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    (j : Var k.sig.bufs .real) (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    k.runInPlaceWith K hK params ins n j h hs = k.runInPlace params ins n j h hs := rfl

end NumLean.KernelLang
