module

public import NumLean.Kernel.Run.Internal.StoreKernel

/-!
# Store kernels on tensors

One launch of the kernel of a store kernel (`StoreKernel.toKernel`) over the axes of `n`. There is no class for
store kernels: these are `Kernel.run`, `Kernel.runNew`, `Kernel.runInPlace` and `Kernel.runInPlaceArr`.

* `StoreKernel.run k params ins n init h`: the work items store into the output that starts as `init`, the flat
  storage of `m` scalars (for an output of small arrays of `w` scalars, `m` is `w` times the number of
  elements; `Tensor.flat` and `Tensor.ofFlat` are the two views of a storage, without a copy);
* `StoreKernel.runNew k params ins n m h`: into a fresh output of `m` scalars that the launch makes
  (`Kernel.runNew`: logically from zeros, on a device without initial contents);
* `StoreKernel.runInPlace k params ins n j h hs`: **an update in place**: the input buffer `j`, a buffer of
  reals, is the flat storage of the output, under `StoreKernel.InPlace`;
* `StoreKernel.runInPlaceArr k params ins n j h hs`: **an update in place of a tensor of small arrays**: the input
  buffer `j`, of elements of the type of the values, is the output, under `StoreKernel.InPlaceW`.

Each takes the proof that the store kernel is independent (and may store into the buffer it reads); the
propositions of its kernel follow (`StoreKernel.Lemmas.independent_toKernel`, `inPlace_toKernel`). Nothing is
checked when it runs.

**The kernel object.** `k.toKernel` is a new kernel object at every call, and a backend keeps what it knows about
a kernel by the object. Every launch takes, last, an optional object `K` with the proof `hK` that it is
`k.toKernel` (by default `k.toKernel` itself and `rfl`): a constant `k.built`, or an entry of the table of a family
(`updN.built op r`), for which the proof is found by `rfl`. Logically the launch is that of `k.toKernel`
(`Kernel.built`); its compiled code launches the object `K` and builds no kernel.

The theorems are in `Run/StoreKernel/RunLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace StoreKernel

variable {out : Ty} {P : Option Ty}

/-- **The store kernel on tensors**: the work items of the launch `n` store into the flat storage of the output,
`m` scalars that start as `init`. It takes the proof that the launch is independent; nothing is checked when it
runs. On device tensors this is one launch that stores into the buffer of `init`. -/
@[inline] def run [KernelOps R] (k : StoreKernel out P) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m)
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) : Tensor R (Fin m) :=
  (Kernel.built k.toKernel K hK).run params ins n.dims init
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **The store kernel on tensors, into a fresh output** of `m` scalars that the launch makes
(`Kernel.runNew`). Logically it starts as zeros: this is `StoreKernel.run` from `Tensor.replicate 0`
(`StoreKernel.Lemmas.runNew_eq_run`), and a scalar that no work item stores to is zero. On device tensors it is
one allocation and one launch, with no contents uploaded. -/
@[inline] def runNew [KernelOps R] (k : StoreKernel out P) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m)
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) : Tensor R (Fin m) :=
  (Kernel.built k.toKernel K hK).runNew params ins n.dims m
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **An update in place**: the input buffer `j` of the store kernel, a buffer of reals, is the flat storage of
the output. The work items store into the tensor of that input, and a body may read it: logically the stores are
computed from the contents of the tensor before the launch, and on device tensors this is one launch that reads
and stores into the one buffer, without a copy. It takes the proof of independence and the proof that the launch
may store into the buffer it reads (`StoreKernel.InPlace`). -/
@[inline] def runInPlace [KernelOps R] (k : StoreKernel out P) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx)
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) : Tensor R (Fin (ins.get j).size) :=
  (Kernel.built k.toKernel K hK).runInPlace params ins n.dims j
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (show k.toKernel.InPlace params (Ins.views k.sig.bufs ins) n.dims j.idx (ins.get j).size from
      StoreKernel.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ 1 _ h hs)

/-- **An update in place of a tensor of small arrays**: the input buffer `j` of the store kernel, a buffer of
small arrays of the shape of the values, is the output. The work items store into the storage of that input, and
a body may read it: logically the stores are computed from the contents of the buffer before the launch, and on
device tensors this is one launch that reads and stores into the one buffer, without a copy. It takes the proof
of independence and the proof that the launch may store into the buffer it reads (`StoreKernel.InPlaceW`). -/
@[inline] def runInPlaceArr [KernelOps R] {r : Rank} {s : Shape r} (k : StoreKernel (.arr s) P)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel))
    (hs : k.InPlaceW params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel) s.numel j.idx)
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) :
    Tensor (SmallTensor R s) (Fin (ins.get j).size) :=
  (Kernel.built k.toKernel K hK).runInPlaceArr params ins n.dims j
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (StoreKernel.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ _ _ h hs)

end StoreKernel

end NumLean.KernelLang
