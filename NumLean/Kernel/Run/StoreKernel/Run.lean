/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.StoreKernelLemmas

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

Every launch takes, last, an optional kernel object `K` built once, with the proof `hK` that it is `k.toKernel`
(by default `k.toKernel` and `rfl`), which the compiled code launches without building a kernel: see
`Kernel.built` (`Run/Launch.lean`).

* `StoreKernel.runOperands`: an update in place whose parameters and tensors are arguments (`Run/Operands.lean`), for the small
  operations on vectors.

The theorems are in `Run/StoreKernel/RunLemmas.lean`. Kept here, for the run-time bodies of the operations that are equal to
their launches (`Ops/Internal/`): `Lemmas.runOperands_eq`, `Lemmas.runInPlace_eq_eval`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The launch of a store kernel on operands: `e` work items along one axis, or one without an axis. -/
@[inline] def Operands.launch : (axis : Bool) → (e : Nat) → Grid
  | true, e => ⟨e, [e], rfl⟩
  | false, _ => ⟨1, [], rfl⟩

namespace StoreKernel

variable {out : Ty} {P : Option Ty}

/-- **The store kernel on tensors**: the work items of the launch `n` store into the flat storage of the output,
`m` scalars that start as `init`. It takes the proof that the launch is independent; nothing is checked when it
runs. On device tensors this is one launch that stores into the buffer of `init`. -/
@[inline, jit_unfold] def run [KernelOps R] (k : StoreKernel out P) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m)
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) : Tensor R (Fin m) :=
  (Kernel.built k.toKernel K hK).run params ins n.dims init
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **The store kernel on tensors, into a fresh output** of `m` scalars that the launch makes
(`Kernel.runNew`). Logically it starts as zeros: this is `StoreKernel.run` from `Tensor.replicate 0`
(`StoreKernel.Lemmas.runNew_eq_run`), and a scalar that no work item stores to is zero. On device tensors it is
one allocation and one launch, with no contents uploaded. -/
@[inline, jit_unfold] def runNew [KernelOps R] (k : StoreKernel out P) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) n m)
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) : Tensor R (Fin m) :=
  (Kernel.built k.toKernel K hK).runNew params ins n.dims m
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **An update in place**: the input buffer `j` of the store kernel, a buffer of reals, is the flat storage of
the output. The work items store into the tensor of that input, and a body may read it: logically the stores are
computed from the contents of the tensor before the launch, and on device tensors this is one launch that reads
and stores into the one buffer, without a copy. It takes the proof of independence and the proof that the launch
may store into the buffer it reads (`StoreKernel.InPlace`). -/
@[inline, jit_unfold] def runInPlace [KernelOps R] (k : StoreKernel out P) (params : Env R k.sig.params)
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
@[inline, jit_unfold] def runInPlaceArr [KernelOps R] {r : Rank} {s : Shape r} (k : StoreKernel (.arr s) P)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel))
    (hs : k.InPlaceW params (Ins.views k.sig.bufs ins) n ((ins.get j).size * s.numel) s.numel j.idx)
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) :
    Tensor (SmallTensor R s) (Fin (ins.get j).size) :=
  (Kernel.built k.toKernel K hK).runInPlaceArr params ins n.dims j
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (StoreKernel.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ _ _ h hs)

/-- **An update in place by a launch on operands** (`KernelOps.launchOperands`, `Run/Operands.lean`): `StoreKernel.runInPlace` of a
kernel whose first buffer is the output, with the parameters and the tensors as arguments; on the host nothing is built for them.
It is the reference (`StoreKernel.Lemmas.runOperands_eq`). The kernel object `K` is what the compiled code launches. -/
@[inline, jit_unfold] def runOperands [KernelOps R] (k : StoreKernel .real P) (K : Kernel) (hK : K = k.toKernel) (real : Bool)
    (N B : Nat) (hp : Operands.params real N = k.sig.params) (hb : Operands.bufs true B = k.sig.bufs) (c : R)
    (i0 i1 i2 i3 i4 i5 i6 i7 : Int) {m n p : Nat} (y : Tensor R (Fin m)) (x : Tensor R (Fin n)) (z : Tensor R (Fin p))
    (axis : Bool) (e : Nat)
    (h : k.Independent (Env.cast hp (Operands.env c (Operands.ints i0 i1 i2 i3 i4 i5 i6 i7) real N))
      (Ins.views _ (Ins.cast hb (Operands.ins y x z true B))) (Operands.launch axis e) m)
    (hs : k.InPlace (Env.cast hp (Operands.env c (Operands.ints i0 i1 i2 i3 i4 i5 i6 i7) real N))
      (Ins.views _ (Ins.cast hb (Operands.ins y x z true B))) (Operands.launch axis e) m 0) : Tensor R (Fin m) :=
  (KernelOps.launchOperands (Rt := Rt) K real N true B (by subst hK; exact hp) (by subst hK; exact hb)
    c i0 i1 i2 i3 i4 i5 i6 i7 y x z axis e
    (by subst hK; cases axis <;> exact StoreKernel.Lemmas.independent_toKernel k _ _ _ _ h)
    (fun _ => by subst hK; cases axis <;> exact StoreKernel.Lemmas.inPlace_toKernel k _ _ _ _ 1 _ h hs)).1

/-- **A launch on operands is the reference** on the tuples of the operands. -/
theorem Lemmas.runOperands_eq [KernelOps R] (k : StoreKernel .real P) (K : Kernel) (hK : K = k.toKernel) (real : Bool)
    (N B : Nat) (hp : Operands.params real N = k.sig.params) (hb : Operands.bufs true B = k.sig.bufs) (c : R)
    (i0 i1 i2 i3 i4 i5 i6 i7 : Int) {m n p : Nat} (y : Tensor R (Fin m)) (x : Tensor R (Fin n)) (z : Tensor R (Fin p))
    (axis : Bool) (e : Nat)
    (h : k.Independent (Env.cast hp (Operands.env c (Operands.ints i0 i1 i2 i3 i4 i5 i6 i7) real N))
      (Ins.views _ (Ins.cast hb (Operands.ins y x z true B))) (Operands.launch axis e) m)
    (hs : k.InPlace (Env.cast hp (Operands.env c (Operands.ints i0 i1 i2 i3 i4 i5 i6 i7) real N))
      (Ins.views _ (Ins.cast hb (Operands.ins y x z true B))) (Operands.launch axis e) m 0) :
    k.runOperands K hK real N B hp hb c i0 i1 i2 i3 i4 i5 i6 i7 y x z axis e h hs
      = k.toKernel.evalTensorAt (Env.cast hp (Operands.env c (Operands.ints i0 i1 i2 i3 i4 i5 i6 i7) real N))
        (Ins.cast hb (Operands.ins y x z true B)) (Operands.launch axis e).dims 0 y := by
  subst hK
  cases axis <;> exact (KernelOps.launchOperands (Rt := Rt) k.toKernel real N true B hp hb c i0 i1 i2 i3 i4 i5 i6 i7 y x z _ e _ _).2

/-- An update in place is the reference from the contents of its buffer. -/
theorem Lemmas.runInPlace_eq_eval [KernelOps R] (k : StoreKernel .real P) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (n : Grid) (j : Var k.sig.bufs .real) (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) (K : Kernel) (hK : K = k.toKernel) :
    k.runInPlace params ins n j h hs K hK = k.toKernel.evalTensorAt params ins n.dims 0 (ins.get j).tensor :=
  congrArg Prod.fst (KernelOps.launch_eq (Rt := Rt) k.toKernel params ins n.dims [.buf j] ()
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    ⟨⟨StoreKernel.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ 1 _ h hs, trivial⟩,
      List.nodup_singleton _⟩)

end StoreKernel

end NumLean.KernelLang
