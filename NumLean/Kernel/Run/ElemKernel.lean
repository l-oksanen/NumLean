module

public import NumLean.Kernel.Run.Internal.ElemKernel
public import NumLean.Kernel.Run.Layout
public import NumLean.Tensor.BasicLemmas

/-!
# A per-element kernel on tensors: one launch of its kernel

`ElemKernel.runFlat k params ins gdims` launches `k.toKernel` (`IR/ElemKernel.lean`) over the axes `gdims` and
returns the flat storage of the output (`ElemKernel.run k params ins J` returns it as a tensor of reals over the
index type `J`, and `ElemKernel.runArr k params ins J` as a tensor of small arrays over `J`): `out.outWidth` scalars per work item, the scalars of its element
(`Ty.scalar`). There is no class for per-element kernels: this is `Kernel.run`, so a backend that runs kernels
runs these.

The launch takes no proof from the caller: `ElemKernel.Lemmas.independent_toKernel`
(`Run/Internal/ElemKernel.lean`) is the proof, once for every per-element kernel. The width of an element type
and its scalars (`Ty.outWidth`, `Ty.scalar`) are in `IR/ElemKernel.lean`; the theorems about the result are in
`Run/ElemKernelLemmas.lean`.

The output of a launch is fresh: logically `runFlat` is `Kernel.run` from a tensor of zeros, and its compiled
code is `ElemKernel.runFlatNew`, the launch without initial contents (`Kernel.runNew`). Proof obligations kept
here: `Lemmas.ofFn_zero_eq_replicate`, `ElemKernel.Lemmas.runFlat_eq_new` and `runFlat_eq_runFlatNew` (the
`@[csimp]` equation),
`Lemmas.axesSize_shape`.

`ElemKernel.runFlatWith`, `runWith`, `runArrWith`, `runInPlaceWith` are the launches with the kernel object built
once (a constant or a table entry) in place of `k.toKernel`, which is a new object at every call.

`ElemKernel.runInPlace k params ins j h` is the launch of a kernel of reals that stores into its input buffer
`j` (`Kernel.runInPlace` of `k.toKernel`): an update `y[i] := f(y[i], …)` written as a per-element kernel.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {out : Ty}

/-- **The launch of a per-element kernel**, the flat storage of its output: one launch of `k.toKernel` over the
axes `gdims`, with one work item per position of the axes. The scalars `w g, …, w g + w - 1` of the result are the
element `k.evalAt … g` of the work item `g` (`ElemKernel.Lemmas.getElem_runFlat`). No proof is asked of the
caller. -/
def ElemKernel.runFlat [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  k.toKernel.run params ins gdims (Tensor.ofFn fun _ => 0)
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) gdims _)

/-- **The launch of a per-element kernel, as it is compiled**: `ElemKernel.runFlat` into a fresh output
(`Kernel.runNew`), without a tensor of zeros to start from. A per-element kernel stores to every scalar of its
output, so the two are equal (`ElemKernel.Lemmas.runFlat_eq_runFlatNew`, which is `@[csimp]`: every compiled
`runFlat`, `run`, `runArr` is this function). On device tensors it is one allocation and one launch. -/
def ElemKernel.runFlatNew [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  k.toKernel.runNew params ins gdims _
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) gdims _)

/-! ### Proof obligations: the compiled `runFlat` -/

/-- The tensor of zeros that `ElemKernel.runFlat` starts from is the tensor that one fill gives. -/
theorem Lemmas.ofFn_zero_eq_replicate (m : Nat) :
    (Tensor.ofFn fun _ => 0 : Tensor R (Fin m)) = Tensor.replicate 0 := by
  ext i
  rw [Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_replicate]

/-- **The launch of a per-element kernel is its launch into a fresh output.** -/
theorem ElemKernel.Lemmas.runFlat_eq_new [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) : k.runFlat params ins gdims = k.runFlatNew params ins gdims := by
  unfold ElemKernel.runFlat ElemKernel.runFlatNew
  rw [Kernel.Lemmas.runNew_eq_run, Lemmas.ofFn_zero_eq_replicate]

/-- The compiled `ElemKernel.runFlat` launches into a fresh output (`@[csimp]`, for `ElemKernel.runFlat` and
through it for `ElemKernel.run` and `ElemKernel.runArr`). -/
@[csimp] theorem ElemKernel.Lemmas.runFlat_eq_runFlatNew : @ElemKernel.runFlat = @ElemKernel.runFlatNew := by
  funext R Rs _ Rt _ _ _ out _ k params ins gdims
  exact ElemKernel.Lemmas.runFlat_eq_new k params ins gdims

/-! ### The result as a tensor over an index type

Proof obligation: `Lemmas.axesSize_shape` (the number of work items of a launch over the axes of an index type
is the number of its indices), for `ElemKernel.run`. -/

/-- The axes of a tensor index type have as many positions as the type has indices. -/
theorem Lemmas.axesSize_shape (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] : axesSize sh.toList = nJ := by
  rw [Lemmas.axesSize_eq_prod, ← Axes.Lemmas.numel_eq_prod]
  exact (TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := q)).symm

/-- **The launch of a per-element kernel of reals over an index type**: one work item per index of `J` (at its
row-major position, with the axes of `J` as the axes of the launch), and the tensor of their elements, a view of
the storage that the launch fills. On device tensors this is one launch. -/
def ElemKernel.run [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] : Tensor R J :=
  (k.runFlat params ins sh.toList).reindex (J := J) (by
    show axesSize sh.toList * 1 = nJ
    rw [Nat.mul_one, Lemmas.axesSize_shape J])

/-- **The launch of a per-element kernel of small arrays over an index type**: one work item per index of `J`,
and the tensor of their elements (`(SmallTensor R s)^[J]`), a view of the storage that the launch fills. -/
def ElemKernel.runArr [KernelOps R] {r : Rank} {s : Shape r} (k : ElemKernel (.arr s))
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank}
    {sh : Shape q} [TensorIndexType J nJ q sh] : Tensor (SmallTensor R s) J :=
  -- the flat storage `Tensor R (Fin (axesSize sh.toList * s.numel))`, seen as `nJ` small tensors of `s.numel` scalars
  Tensor.ofFlat ((k.runFlat params ins sh.toList).reindex (J := Fin (nJ * s.numel)) (by
    show axesSize sh.toList * s.numel = nJ * s.numel
    rw [Lemmas.axesSize_shape J]))

/-- **A per-element kernel in place**: the input buffer `j` of the kernel is the output. One work item per
entry of the buffer; the work item `g` stores its element at the entry `g`, and it may read the buffer (at `g`:
`ElemKernel.Lemmas.inPlace_of_own`). This is `Kernel.runInPlace` of `k.toKernel` over one axis: logically the
elements are computed from the contents of the buffer before the launch
(`ElemKernel.Lemmas.getElem_runInPlace`), and on device tensors it is one launch that reads and stores into the
one buffer, without a copy. It takes the proof that the launch may store into the buffer it reads
(`Kernel.InPlace` of its kernel); independence holds for every per-element kernel. -/
def ElemKernel.runInPlace [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (j : Var k.sig.bufs .real)
    (h : k.toKernel.InPlace params (Ins.views k.sig.bufs ins) [(ins.get j).size] j.idx (ins.get j).size) :
    Tensor R (Fin (ins.get j).size) :=
  k.toKernel.runInPlace params ins [(ins.get j).size] j
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) _ _) h

/-! ### Launches with the kernel built once

`k.toKernel` is a new kernel object at every call. The launches below take the object `K` with the proof that it is
`k.toKernel`: a constant `k.built`, or an entry of the table of a family (`gatherK.built r`), for which the
proof is `rfl`. Logically each is the launch above, by definition (so a proof unfolds it, or rewrites with
`ElemKernel.Lemmas.runFlatWith_eq`, `runWith_eq`, `runArrWith_eq`, `runInPlaceWith_eq`, and goes on as before);
its compiled code (`….impl`, by `@[csimp]`) launches the object `K` (`Kernel.built`), into a fresh output, and
builds no kernel.

Proof obligations kept here, the `@[csimp]` equations: `ElemKernel.Lemmas.runFlatWith_eq_impl`,
`runWith_eq_impl`, `runArrWith_eq_impl`, `runInPlaceWith_eq_impl`. -/

/-- **`ElemKernel.runFlat` with the kernel `K` of the per-element kernel built before**: the compiled code
launches the object `K` and does not build `k.toKernel`. -/
def ElemKernel.runFlatWith [KernelOps R] (k : ElemKernel out) (K : Kernel) (_hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) :
    Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  k.runFlat params ins gdims

/-- The compiled `ElemKernel.runFlatWith`: the launch of the object `K` into a fresh output
(`Kernel.runNew`). -/
@[inline] def ElemKernel.runFlatWith.impl [KernelOps R] (k : ElemKernel out) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) :
    Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  (Kernel.built k.toKernel K hK).runNew params ins gdims _
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) gdims _)

/-- The compiled `ElemKernel.runFlatWith` launches the kernel object given, into a fresh output (`@[csimp]`). -/
@[csimp] theorem ElemKernel.Lemmas.runFlatWith_eq_impl : @ElemKernel.runFlatWith = @ElemKernel.runFlatWith.impl := by
  funext R Rs _ Rt _ _ _ out _ k K hK params ins gdims
  exact ElemKernel.Lemmas.runFlat_eq_new k params ins gdims

/-- **`ElemKernel.run` with the kernel `K` of the per-element kernel built before.** -/
def ElemKernel.runWith [KernelOps R] (k : ElemKernel .real) (K : Kernel) (_hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank}
    {sh : Shape q} [TensorIndexType J nJ q sh] : Tensor R J :=
  k.run params ins J

/-- The compiled `ElemKernel.runWith`: a view of the storage that the launch of the object `K` fills. -/
@[inline] def ElemKernel.runWith.impl [KernelOps R] (k : ElemKernel .real) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank}
    {sh : Shape q} [TensorIndexType J nJ q sh] : Tensor R J :=
  (k.runFlatWith K hK params ins sh.toList).reindex (J := J) (by
    show axesSize sh.toList * 1 = nJ
    rw [Nat.mul_one, Lemmas.axesSize_shape J])

/-- The compiled `ElemKernel.runWith` launches the kernel object given (`@[csimp]`). -/
@[csimp] theorem ElemKernel.Lemmas.runWith_eq_impl : @ElemKernel.runWith = @ElemKernel.runWith.impl := rfl

/-- **`ElemKernel.runArr` with the kernel `K` of the per-element kernel built before.** -/
def ElemKernel.runArrWith [KernelOps R] {r : Rank} {s : Shape r} (k : ElemKernel (.arr s)) (K : Kernel)
    (_hK : K = k.toKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat}
    [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] : Tensor (SmallTensor R s) J :=
  k.runArr params ins J

/-- The compiled `ElemKernel.runArrWith`: a view of the storage that the launch of the object `K` fills. -/
@[inline] def ElemKernel.runArrWith.impl [KernelOps R] {r : Rank} {s : Shape r} (k : ElemKernel (.arr s))
    (K : Kernel) (hK : K = k.toKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat}
    [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] : Tensor (SmallTensor R s) J :=
  Tensor.ofFlat ((k.runFlatWith K hK params ins sh.toList).reindex (J := Fin (nJ * s.numel)) (by
    show axesSize sh.toList * s.numel = nJ * s.numel
    rw [Lemmas.axesSize_shape J]))

/-- The compiled `ElemKernel.runArrWith` launches the kernel object given (`@[csimp]`). -/
@[csimp] theorem ElemKernel.Lemmas.runArrWith_eq_impl : @ElemKernel.runArrWith = @ElemKernel.runArrWith.impl := rfl

/-- **`ElemKernel.runInPlace` with the kernel `K` of the per-element kernel built before.** -/
def ElemKernel.runInPlaceWith [KernelOps R] (k : ElemKernel .real) (K : Kernel) (_hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (j : Var k.sig.bufs .real)
    (h : k.toKernel.InPlace params (Ins.views k.sig.bufs ins) [(ins.get j).size] j.idx (ins.get j).size) :
    Tensor R (Fin (ins.get j).size) :=
  k.runInPlace params ins j h

/-- The compiled `ElemKernel.runInPlaceWith`: the launch of the object `K`. -/
@[inline] def ElemKernel.runInPlaceWith.impl [KernelOps R] (k : ElemKernel .real) (K : Kernel) (hK : K = k.toKernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (j : Var k.sig.bufs .real)
    (h : k.toKernel.InPlace params (Ins.views k.sig.bufs ins) [(ins.get j).size] j.idx (ins.get j).size) :
    Tensor R (Fin (ins.get j).size) :=
  (Kernel.built k.toKernel K hK).runInPlace params ins [(ins.get j).size] j
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) _ _) h

/-- The compiled `ElemKernel.runInPlaceWith` launches the kernel object given (`@[csimp]`). -/
@[csimp] theorem ElemKernel.Lemmas.runInPlaceWith_eq_impl :
    @ElemKernel.runInPlaceWith = @ElemKernel.runInPlaceWith.impl := rfl

end Tensor

end NumLean.KernelLang
