/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.Internal.ElemKernel
public import NumLean.Kernel.Run.Layout
public import NumLean.Tensor.BasicLemmas

/-!
# A per-element kernel on tensors: one launch of its kernel

A per-element kernel runs through its kernel `k.toKernel` (`IR/ElemKernel.lean`). There is no class for
per-element kernels: a launch is `Kernel.run`, so a backend that runs kernels runs these.

* `ElemKernel.runFlat k params ins gdims`: one launch over the axes `gdims`, with the flat storage of the output
  as its result: `out.outWidth` scalars per work item, the scalars of its element (`Ty.scalar`);
* `ElemKernel.run k params ins J`: the same for a kernel of reals, as a tensor over the index type `J`;
* `ElemKernel.runArr k params ins J`: the same for a kernel of small arrays, as a tensor of small arrays over
  `J`;
* `ElemKernel.runFlatInPlace k params ins gdims j h`: the launch that stores into its input buffer `j` of reals
  (`Kernel.runInPlace` of `k.toKernel`), for elements of any width; `ElemKernel.runArrInPlace`: the same for a kernel of
  small arrays and a buffer of them; `ElemKernel.runInPlace`: a kernel of reals with one work item per entry of the
  buffer, an update `y[i] := f(y[i], …)` written as a per-element kernel.

The launch takes no proof of independence from the caller: `ElemKernel.Lemmas.independent_toKernel` (kept here,
proved in `Run/Internal/ElemKernel.lean`) is the proof, once for every per-element kernel.

The output of a launch is fresh: logically `runFlat` is `Kernel.run` from a tensor of zeros, and its compiled
code is `ElemKernel.runFlatNew`, the launch without initial contents (`Kernel.runNewCovered`).

Every launch takes, last, an optional kernel object `K` built once, with the proof `hK` that it is `k.toKernel`
(by default `k.toKernel` and `rfl`), which the compiled code launches without building a kernel: see
`Kernel.built` (`Run/Launch.lean`).

The width of an element type and its scalars (`Ty.outWidth`, `Ty.scalar`) are in `IR/ElemKernel.lean`; the
theorems about the result are in `Run/ElemKernelLemmas.lean`. Proof obligations kept here:
`ElemKernel.Lemmas.independent_toKernel`, `covers_toKernel`, `Lemmas.ofFn_zero_eq_replicate`, `ElemKernel.Lemmas.runFlat_eq_new`
and `runFlat_eq_runFlatNew` (the `@[csimp]` equation), `Lemmas.axesSize_shape`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### Proof obligation: the launch of a per-element kernel is independent -/

section Independent

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {out : Ty}

/-- **The launch of the kernel of a per-element kernel is independent**, for every kernel, parameters, inputs,
axes and size of the output: a work item stores only the scalars of its own element. -/
theorem ElemKernel.Lemmas.independent_toKernel (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (m : Nat) :
    k.toKernel.Independent params bufs gdims m :=
  ElemKernel.Internal.independent_toKernel (k := k) (params := params) (bufs := bufs) (gdims := gdims) (m := m)

/-- **A per-element kernel stores to every scalar of its output** (`Kernel.Covers` of its one output): the
hypothesis of a launch into a fresh output that is not filled (`Kernel.runNewCovered`, `Host.Code.runNew`). -/
theorem ElemKernel.Lemmas.covers_toKernel (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) :
    ∀ d : Fin (axesSize gdims * out.outWidth), ∃ x : R,
      ((d.val : Int), x) ∈ k.toKernel.outStores params bufs gdims 0 :=
  ElemKernel.Internal.covers_toKernel (k := k) (params := params) (bufs := bufs) (gdims := gdims)

end Independent

section Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {out : Ty}

/-- **The launch of a per-element kernel**, the flat storage of its output: one launch of `k.toKernel` over the
axes `gdims`, with one work item per position of the axes. The scalars `w g, …, w g + w - 1` of the result are the
element `k.evalAt … g` of the work item `g` (`ElemKernel.Lemmas.getElem_runFlat`). No proof is asked of the
caller. The kernel object `K` (by default `k.toKernel`) is what the compiled code launches. -/
@[jit_unfold]
def ElemKernel.runFlat [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) :
    Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  (Kernel.built k.toKernel K hK).run params ins gdims (Tensor.ofFn fun _ => 0)
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) gdims _)

/-- **The launch of a per-element kernel, as it is compiled**: `ElemKernel.runFlat` into a fresh output
without initial contents (`Kernel.runNewCovered`): a per-element kernel stores to every scalar of its output
(`ElemKernel.Lemmas.covers_toKernel`), so no backend fills it, and the two are equal
(`ElemKernel.Lemmas.runFlat_eq_runFlatNew`, which is `@[csimp]`: every compiled `runFlat`, `run`, `runArr` is this
function). It is one allocation and one launch. -/
@[inline, jit_unfold] def ElemKernel.runFlatNew [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) :
    Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  (Kernel.built k.toKernel K hK).runNewCovered params ins gdims _
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) gdims _)
    (ElemKernel.Lemmas.covers_toKernel k params (Ins.views k.sig.bufs ins) gdims)

/-! ### Proof obligations: the compiled `runFlat` -/

/-- The tensor of zeros that `ElemKernel.runFlat` starts from is the tensor that one fill gives. -/
theorem Lemmas.ofFn_zero_eq_replicate (m : Nat) :
    (Tensor.ofFn fun _ => 0 : Tensor R (Fin m)) = Tensor.replicate 0 := by
  ext i
  rw [Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_replicate]

/-- **The launch of a per-element kernel is its launch into a fresh output.** -/
theorem ElemKernel.Lemmas.runFlat_eq_new [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (K : Kernel) (hK : K = k.toKernel) :
    k.runFlat params ins gdims K hK = k.runFlatNew params ins gdims K hK := by
  unfold ElemKernel.runFlat ElemKernel.runFlatNew
  rw [Kernel.Lemmas.runNewCovered_eq_runNew, Kernel.Lemmas.runNew_eq_run, Lemmas.ofFn_zero_eq_replicate]

/-- The compiled `ElemKernel.runFlat` launches into a fresh output (`@[csimp]`, for `ElemKernel.runFlat` and
through it for `ElemKernel.run` and `ElemKernel.runArr`). -/
@[csimp] theorem ElemKernel.Lemmas.runFlat_eq_runFlatNew : @ElemKernel.runFlat = @ElemKernel.runFlatNew := by
  funext R Rs _ Rt _ _ _ out _ k params ins gdims K hK
  exact ElemKernel.Lemmas.runFlat_eq_new k params ins gdims K hK

/-! ### The result as a tensor over an index type

Proof obligation: `Lemmas.axesSize_shape` (the number of work items of a launch over the axes of an index type
is the number of its indices), for `ElemKernel.run`. -/

/-- The axes of a tensor index type have as many positions as the type has indices. -/
theorem Lemmas.axesSize_shape (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] : axesSize sh.toList = nJ := by
  rw [Lemmas.axesSize_eq_prod, ← HTuple.Lemmas.numel_eq_prod]
  exact (TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := q)).symm

/-- **The launch of a per-element kernel of reals over an index type**: one work item per index of `J` (at its
row-major position, with the axes of `J` as the axes of the launch), and the tensor of their elements, a view of
the storage that the launch fills. On device tensors this is one launch. -/
@[inline, jit_unfold] def ElemKernel.run [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) : Tensor R J :=
  (k.runFlat params ins sh.toList K hK).reindex (J := J) (by
    show axesSize sh.toList * 1 = nJ
    rw [Nat.mul_one, Lemmas.axesSize_shape J])

/-- **The launch of a per-element kernel of small arrays over an index type**: one work item per index of `J`,
and the tensor of their elements (`(SmallTensor R s)^[J]`), a view of the storage that the launch fills. -/
@[inline, jit_unfold] def ElemKernel.runArr [KernelOps R] {r : Rank} {s : Shape r} (k : ElemKernel (.arr s))
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank}
    {sh : Shape q} [TensorIndexType J nJ q sh] (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) :
    Tensor (SmallTensor R s) J :=
  -- the flat storage `Tensor R (Fin (axesSize sh.toList * s.numel))`, seen as `nJ` small tensors of `s.numel` scalars
  Tensor.ofFlat ((k.runFlat params ins sh.toList K hK).reindex (J := Fin (nJ * s.numel)) (by
    show axesSize sh.toList * s.numel = nJ * s.numel
    rw [Lemmas.axesSize_shape J]))

/-- **A per-element kernel in place, over the axes `gdims`**: the input buffer `j` of reals is the output, its flat storage
(`out.outWidth` scalars per work item). The work item `g` stores the scalars of its element at `w g, …, w g + w - 1`, and it
may read the buffer there (`ElemKernel.Lemmas.inPlaceW_of_ownLoads`). It takes the proof that the launch may store into the
buffer it reads (`Kernel.InPlace` of its kernel). Logically the elements are computed from the contents of the buffer
before the launch (`ElemKernel.Lemmas.getElem_runFlatInPlace`). -/
@[inline, jit_unfold] def ElemKernel.runFlatInPlace [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.toKernel.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size)
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) : Tensor R (Fin (ins.get j).size) :=
  (Kernel.built k.toKernel K hK).runInPlace params ins gdims j
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) _ _) h

/-- **A per-element kernel of small arrays in place, over the axes `gdims`**: the input buffer `j` of small arrays is the
output. The work item `g` stores its element at the entry `g`, and it may read the buffer there. -/
@[inline, jit_unfold] def ElemKernel.runArrInPlace [KernelOps R] {r : Rank} {s : Shape r} (k : ElemKernel (.arr s))
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs (.arr s))
    (h : k.toKernel.InPlaceW params (Ins.views k.sig.bufs ins) gdims s.numel j.idx ((ins.get j).size * s.numel))
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) : Tensor (SmallTensor R s) (Fin (ins.get j).size) :=
  (Kernel.built k.toKernel K hK).runInPlaceArr params ins gdims j
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) _ _) h

/-- **A per-element kernel in place**: the input buffer `j` of the kernel is the output. One work item per
entry of the buffer; the work item `g` stores its element at the entry `g`, and it may read the buffer (at `g`:
`ElemKernel.Lemmas.inPlace_of_own`). This is `Kernel.runInPlace` of `k.toKernel` over one axis: logically the
elements are computed from the contents of the buffer before the launch
(`ElemKernel.Lemmas.getElem_runInPlace`), and on device tensors it is one launch that reads and stores into the
one buffer, without a copy. It takes the proof that the launch may store into the buffer it reads
(`Kernel.InPlace` of its kernel); independence holds for every per-element kernel. -/
@[inline, jit_unfold] def ElemKernel.runInPlace [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (j : Var k.sig.bufs .real)
    (h : k.toKernel.InPlace params (Ins.views k.sig.bufs ins) [(ins.get j).size] j.idx (ins.get j).size)
    (K : Kernel := k.toKernel) (hK : K = k.toKernel := by rfl) : Tensor R (Fin (ins.get j).size) :=
  k.runFlatInPlace params ins [(ins.get j).size] j h K hK

end Tensor

end NumLean.KernelLang
