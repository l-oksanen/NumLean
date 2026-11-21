module

public import NumLean.Kernel.Run.Internal.StoreKernel

/-!
# Store kernels on tensors

`StoreKernel.run k params ins n init h` is one launch of the kernel of the store kernel (`StoreKernel.toKernel`)
over the axes of `n`: the work items store into the output that starts as `init`. It takes the proof that the
store kernel is independent; the independence of its kernel follows
(`StoreKernel.Lemmas.independent_toKernel`). There is no class for store kernels: this is `Kernel.run`.

`StoreKernel.runNew k params ins n m h` is the launch into a fresh output of `m` elements, for a kernel that
starts from nothing (`Kernel.runNew`: logically from zeros, on a device without initial contents).

`StoreKernel.runInPlace k params ins n j h hs` is the launch that stores into its input buffer `j`
(`Kernel.runInPlace`), under `StoreKernel.InPlace`.

`StoreKernel.Lemmas.getElem_run`, `getElem_runNew`, `getElem_runInPlace` (`Run/StoreKernel/RunLemmas.lean`): the result is the
specification `StoreKernel.evalSeq`, entry by entry, in every model and on every backend.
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

/-- **The store kernel on tensors, into a fresh output**: the work items of the launch `n` store into an output
of `m` elements that the launch makes (`Kernel.runNew`). Logically it starts as zeros: this is `StoreKernel.run`
from `Tensor.replicate 0` (`StoreKernel.Lemmas.runNew_eq_run`), and an element that no work item stores to is
zero. On device tensors it is one allocation and one launch, with no contents uploaded. -/
def StoreKernel.runNew [KernelOps R] (k : StoreKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  k.toKernel.runNew params ins n.dims m
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **An update in place**: the input buffer `j` of the store kernel is the output. The work items store into the
tensor of that input, and a body may read it: logically the stores are computed from the contents of the tensor
before the launch, and on device tensors this is one launch that reads and stores into the one buffer, without a
copy. It takes the proof of independence and the proof that the launch may store into the buffer it reads
(`StoreKernel.InPlace`); the two propositions of its kernel follow
(`StoreKernel.Lemmas.independent_toKernel`, `inPlace_toKernel`). Nothing is checked when it runs. -/
def StoreKernel.runInPlace [KernelOps R] (k : StoreKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    Tensor R (Fin (ins.get j).size) :=
  k.toKernel.runInPlace params ins n.dims j
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (StoreKernel.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ _ h hs)

end NumLean.KernelLang
