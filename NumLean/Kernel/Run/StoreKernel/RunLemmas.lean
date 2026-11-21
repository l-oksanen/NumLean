module

public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The launch of a store kernel computes its specification

`StoreKernel.Lemmas.getElem_run`: the entry `i` of `StoreKernel.run` is the entry `i` of `StoreKernel.evalSeq`
from the initial contents, in every model and on every backend. A proof about a store kernel is therefore about
`countAt`, `destAt` and `valAt`, and never looks at the kernel underneath.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The launch of a store kernel is its specification**: the output after the stores of the work items in
order, from the initial contents. -/
theorem StoreKernel.Lemmas.getElem_run [KernelOps R] (k : StoreKernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) (i : Fin m) :
    (k.run params ins n init h)[i] = k.evalSeq params (Ins.views k.sig.bufs ins) n m (initFn init) i.val := by
  unfold StoreKernel.run Kernel.run StoreKernel.evalSeq
  rw [KernelOps.run_eq, ← Kernel.Lemmas.evalTensorAt_zero, Kernel.Lemmas.getElem_evalTensorAt,
    StoreKernel.Lemmas.outStores_toKernel]

end NumLean.KernelLang
