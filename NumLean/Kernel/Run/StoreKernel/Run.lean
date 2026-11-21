module

public import NumLean.Kernel.Run.Internal.StoreKernel

/-!
# Store kernels on tensors

`StoreKernel.run k params ins n init h` is one launch of the kernel of the store kernel (`StoreKernel.toKernel`)
over the axes of `n`: the work items store into the output that starts as `init`. It takes the proof that the
store kernel is independent; the independence of its kernel follows
(`StoreKernel.Lemmas.independent_toKernel`). There is no class for store kernels: this is `Kernel.run`.

`StoreKernel.Lemmas.getElem_run` (`Run/StoreKernel/RunLemmas.lean`): the result is the specification
`StoreKernel.evalSeq`, entry by entry, in every model and on every backend.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The store kernel on tensors**: the work items of the launch `n` store into the output that starts as
`init`. It takes the proof that the launch is independent; nothing is checked when it runs. On device tensors this
is one launch that stores into the buffer of `init`. -/
def StoreKernel.run [KernelOps R] (k : StoreKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    Tensor R (Fin m) :=
  k.toKernel.run params ins n.dims init
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

end NumLean.KernelLang
