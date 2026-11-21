module

public import NumLean.Kernel.Run.Internal.StoreKernelT

/-!
# Store kernels of any element type on tensors

One launch of the kernel of a `StoreKernelT out` (`StoreKernelT.toKernel`) over the axes of `n`. There is no
class for store kernels: these are `Kernel.run`, `Kernel.runNew` and `Kernel.runInPlaceArr`.

* `StoreKernelT.run k params ins n init h`: the work items store into the output that starts as `init`, the flat
  storage of `m` scalars (for an output of small arrays of `w` scalars, `m` is `w` times the number of
  elements; `Tensor.flat` and `Tensor.ofFlat` are the two views of a storage, without a copy);
* `StoreKernelT.runNew k params ins n m h`: into a fresh output of `m` scalars (logically from zeros);
* `StoreKernelT.runInPlaceArr k params ins n j h hs`: **an update in place of a tensor of small arrays**: the
  input buffer `j`, of elements of the type of the values, is the output, under `StoreKernelT.InPlace`. For an
  output of reals this is `StoreKernel.runInPlace`.

`StoreKernelT.runWith`, `runNewWith`, `runInPlaceArrWith` are the three with the kernel object built once
(`Kernel.built`) in place of `k.toKernel`: logically the launches above, by definition; compiled, the launch of
the object given. Proof obligations kept here, the `@[csimp]` equations: `StoreKernelT.Lemmas.runWith_eq_impl`,
`runNewWith_eq_impl`, `runInPlaceArrWith_eq_impl`.

The theorems are in `Run/StoreKernelT/RunLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace StoreKernelT

variable {out : Ty}

/-- **The store kernel on tensors**: the work items of the launch `n` store into the flat storage of the output,
`m` scalars that start as `init`. It takes the proof that the launch is independent; nothing is checked when it
runs. On device tensors this is one launch that stores into the buffer of `init`. -/
def run [KernelOps R] (k : StoreKernelT out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    Tensor R (Fin m) :=
  k.toKernel.run params ins n.dims init
    (StoreKernelT.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **The store kernel on tensors, into a fresh output** of `m` scalars that the launch makes
(`Kernel.runNew`): logically it starts as zeros. -/
def runNew [KernelOps R] (k : StoreKernelT out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  k.toKernel.runNew params ins n.dims m
    (StoreKernelT.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **An update in place of a tensor of small arrays**: the input buffer `j` of the store kernel, a buffer of
small arrays of the shape of the values, is the output. The work items store into the storage of that input, and
a body may read it: logically the stores are computed from the contents of the buffer before the launch, and on
device tensors this is one launch that reads and stores into the one buffer, without a copy. It takes the proof
of independence and the proof that the launch may store into the buffer it reads (`StoreKernelT.InPlace`); the
two propositions of its kernel follow (`StoreKernelT.Lemmas.independent_toKernel`, `inPlace_toKernel`). Nothing
is checked when it runs. -/
def runInPlaceArr [KernelOps R] {r : Rank} {s : Shape r} (k : StoreKernelT (.arr s))
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel))
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel) j.idx) :
    Tensor (SmallTensor R s) (Fin (ins.get j).size) :=
  k.toKernel.runInPlaceArr params ins n.dims j
    (StoreKernelT.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (StoreKernelT.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ _ h hs)

/-! ### Launches with the kernel built once -/

/-- **`StoreKernelT.run` with the kernel `K` of the store kernel built before**: the compiled code launches the
object `K` and does not build `k.toKernel`. -/
def runWith [KernelOps R] (k : StoreKernelT out) (K : Kernel) (_hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  k.run params ins n init h

/-- The compiled `StoreKernelT.runWith`: the launch of the object `K`. -/
@[inline] def runWith.impl [KernelOps R] (k : StoreKernelT out) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  (Kernel.built k.toKernel K hK).run params ins n.dims init
    (StoreKernelT.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- The compiled `StoreKernelT.runWith` launches the kernel object given (`@[csimp]`). -/
@[csimp] theorem Lemmas.runWith_eq_impl : @StoreKernelT.runWith = @StoreKernelT.runWith.impl := rfl

/-- **`StoreKernelT.runNew` with the kernel `K` of the store kernel built before.** -/
def runNewWith [KernelOps R] (k : StoreKernelT out) (K : Kernel) (_hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (m : Nat)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  k.runNew params ins n m h

/-- The compiled `StoreKernelT.runNewWith`: the launch of the object `K`. -/
@[inline] def runNewWith.impl [KernelOps R] (k : StoreKernelT out) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (m : Nat)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  (Kernel.built k.toKernel K hK).runNew params ins n.dims m
    (StoreKernelT.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- The compiled `StoreKernelT.runNewWith` launches the kernel object given (`@[csimp]`). -/
@[csimp] theorem Lemmas.runNewWith_eq_impl : @StoreKernelT.runNewWith = @StoreKernelT.runNewWith.impl := rfl

/-- **`StoreKernelT.runInPlaceArr` with the kernel `K` of the store kernel built before.** -/
def runInPlaceArrWith [KernelOps R] {r : Rank} {s : Shape r} (k : StoreKernelT (.arr s)) (K : Kernel)
    (_hK : K = k.toKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel))
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel) j.idx) :
    Tensor (SmallTensor R s) (Fin (ins.get j).size) :=
  k.runInPlaceArr params ins n j h hs

/-- The compiled `StoreKernelT.runInPlaceArrWith`: the launch of the object `K`. -/
@[inline] def runInPlaceArrWith.impl [KernelOps R] {r : Rank} {s : Shape r} (k : StoreKernelT (.arr s))
    (K : Kernel) (hK : K = k.toKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel))
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel) j.idx) :
    Tensor (SmallTensor R s) (Fin (ins.get j).size) :=
  (Kernel.built k.toKernel K hK).runInPlaceArr params ins n.dims j
    (StoreKernelT.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (StoreKernelT.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ _ h hs)

/-- The compiled `StoreKernelT.runInPlaceArrWith` launches the kernel object given (`@[csimp]`). -/
@[csimp] theorem Lemmas.runInPlaceArrWith_eq_impl :
    @StoreKernelT.runInPlaceArrWith = @StoreKernelT.runInPlaceArrWith.impl := rfl

end StoreKernelT

end NumLean.KernelLang
