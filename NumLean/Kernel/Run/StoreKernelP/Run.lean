module

public import NumLean.Kernel.Run.Internal.StoreKernelP

/-!
# Store kernels with a prelude on tensors

`StoreKernelP.runInPlace k params ins n j h hs` is the launch of the kernel of a store kernel with a prelude
(`StoreKernelP.toKernel`) over the axes of `n` that stores into its input buffer `j` (`Kernel.runInPlace`), under
independence and `StoreKernelP.InPlace`; the two propositions of its kernel follow
(`StoreKernelP.Lemmas.independent_toKernel`, `inPlace_toKernel`). `StoreKernelP.run` is the launch into an
output that starts as `init`.

`StoreKernelP.runWith`, `runInPlaceWith` are the launches with the kernel object built once (a constant) in place
of `k.toKernel`, which is a new object at every call.

`StoreKernelP.Lemmas.getElem_run`, `getElem_runInPlace` (`Run/StoreKernelP/RunLemmas.lean`): the result is the
specification `StoreKernelP.evalSeq`, entry by entry, in every model and on every backend.

Proof obligations kept here, the `@[csimp]` equations: `StoreKernelP.Lemmas.runWith_eq_impl`,
`runInPlaceWith_eq_impl`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The store kernel with a prelude on tensors**: the work items of the launch `n` store into the output that
starts as `init`. It takes the proof that the launch is independent; nothing is checked when it runs. -/
def StoreKernelP.run [KernelOps R] (k : StoreKernelP) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    Tensor R (Fin m) :=
  k.toKernel.run params ins n.dims init
    (StoreKernelP.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **An update in place**: the input buffer `j` of the store kernel with a prelude is the output. The work items
store into the tensor of that input, and a body may read it: logically the stores are computed from the contents
of the tensor before the launch. It takes the proof of independence and the proof that the launch may store into
the buffer it reads (`StoreKernelP.InPlace`). Nothing is checked when it runs. -/
def StoreKernelP.runInPlace [KernelOps R] (k : StoreKernelP) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    Tensor R (Fin (ins.get j).size) :=
  k.toKernel.runInPlace params ins n.dims j
    (StoreKernelP.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (StoreKernelP.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ _ h hs)

/-! ### Launches with the kernel built once -/

/-- **`StoreKernelP.run` with the kernel `K` of the store kernel built before**: the compiled code launches the
object `K` and does not build `k.toKernel`. -/
def StoreKernelP.runWith [KernelOps R] (k : StoreKernelP) (K : Kernel) (_hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  k.run params ins n init h

/-- The compiled `StoreKernelP.runWith`: the launch of the object `K`. -/
@[inline] def StoreKernelP.runWith.impl [KernelOps R] (k : StoreKernelP) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  (Kernel.built k.toKernel K hK).run params ins n.dims init
    (StoreKernelP.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- The compiled `StoreKernelP.runWith` launches the kernel object given (`@[csimp]`). -/
@[csimp] theorem StoreKernelP.Lemmas.runWith_eq_impl : @StoreKernelP.runWith = @StoreKernelP.runWith.impl := rfl

/-- **`StoreKernelP.runInPlace` with the kernel `K` of the store kernel built before.** -/
def StoreKernelP.runInPlaceWith [KernelOps R] (k : StoreKernelP) (K : Kernel) (_hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    Tensor R (Fin (ins.get j).size) :=
  k.runInPlace params ins n j h hs

/-- The compiled `StoreKernelP.runInPlaceWith`: the launch of the object `K`. -/
@[inline] def StoreKernelP.runInPlaceWith.impl [KernelOps R] (k : StoreKernelP) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    Tensor R (Fin (ins.get j).size) :=
  (Kernel.built k.toKernel K hK).runInPlace params ins n.dims j
    (StoreKernelP.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (StoreKernelP.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ _ h hs)

/-- The compiled `StoreKernelP.runInPlaceWith` launches the kernel object given (`@[csimp]`). -/
@[csimp] theorem StoreKernelP.Lemmas.runInPlaceWith_eq_impl :
    @StoreKernelP.runInPlaceWith = @StoreKernelP.runInPlaceWith.impl := rfl

end NumLean.KernelLang
