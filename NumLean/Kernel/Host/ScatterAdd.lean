module

public import NumLean.Interface.Host.FloatTensorScatter
public import NumLean.Kernel.Host.Lib.ScatterRed
public import NumLean.Kernel.Host.NativeCode
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Ops.ScatterAdd

/-!
# The ordered scatter-add of the host: a dispatch between NumLean's loop and the compiled launch

`TensorScatterAddOps` (`NumLean/Interface/TensorScatter.lean`) promises **the exact result**: on the `Vector`s,
`Vector.tensorScatterAdd`, whose additions into one destination are in the order of the indices. The compiled
launch `Ops.scatterAddRed` (`Ops/ScatterAdd.lean`: one work item per destination, its contributions in order) has
that result bit for bit, so the dispatch below is **equal** to NumLean's generic instance
(`Host.Lemmas.scatterAddAuto_eq`, `Host/ScatterAddLemmas.lean`): only the code changes.

* `Host.Ops.scatterRedWith F src srcMap dst dstMap A hA`: the compiled launch on the normalised axes `A` (computed
  once by the caller), through the compiled members `F` of the family `scatterRedN`
  (`scatterRedN.host32`, `scatterRedN.host64`, `Host/Lib/ScatterRed.lean`);
* `Host.scatterAddAuto F thr`: **the dispatch**: NumLean's generic loop (`ArrayType.tensorScatterAdd`) under the
  interpreter of Lean (`Host.nativeCode`), below `thr` indices, and when the plan of the launch does not apply
  (`ScatterAdd.ok` of the normalised axes: more than one axis along which the destination does not move after
  the normalisation, or destination strides that `ScatterAdd.injCheck` does not accept), and for the calls the
  launch serves worse (`Host.serves`: an injective destination; a large source read across the cache); the
  compiled launch otherwise;
* `Host.scatterAddThreshold32`, `scatterAddThreshold64`: the measured thresholds
  (`ai/notes/kernel_host_benchmarks.md`);
* `Host.tensorScatterAddOpsAuto32 : TensorScatterAddOps (Buffer Float32) Float32` and
  `Host.tensorScatterAddOpsAuto64 : TensorScatterAddOps (Buffer Float64) Float64`: the structures. They are **the
  code** of the instances `instTensorScatterAddOpsBufferFloat32`, `instTensorScatterAddOpsBufferFloat64`
  (`Interface/Host/FloatTensorScatter.lean`, the generic instance under a name), attached by `@[csimp]`
  (`Host/ScatterAddCode.lean`), as for the tensor algebra of the complex scalars: the instance stays below the
  kernel language, where every module sees the same one.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor KernelLang.Ops

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The compiled ordered scatter-add** on the normalised axes `A` of the two layouts (the plan applies, `hA`):
`Ops.scatterAddRed` with the compiled members `F` of `scatterRedN`, the integers of the launch from one list
(`Env.intsL`). It is `Ops.scatterAddRed` when `A` is `scatterAxes srcMap dstMap`
(`Host.Ops.Lemmas.scatterRedWith_eq`). -/
@[specialize] def Ops.scatterRedWith (F : Family (fun p => (scatterRedN p).toKernel) R) {m n : Nat} (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (A : List (Nat × List Int))
    (hA : ScatterAdd.ok A = true) : R^[m] :=
  F.runInPlaceS (scatterGrid A).dims.length
    (Env.intsL (scatterInts A (Layout.offZ srcMap) (Layout.offZ dstMap)) _)
    (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) (scatterGrid A) .here
    (by
      rw [Ops.Lemmas.intsL_eq]
      exact Update.Lemmas.scatterRedN_independent _ _ _ _ _ _
        (ScatterAdd.Lemmas.posN_inj _ (ScatterAdd.Lemmas.injCheck_of_ok hA) _ _))
    (by
      rw [Ops.Lemmas.intsL_eq]
      exact Update.Lemmas.scatterRedN_inPlace _ _ _ _ _ _)

/-- The axis along which the destination does not move is the innermost axis of the source in memory: its source
stride is at most the source stride of every other axis. Then a work item of the launch reads consecutive or
nearby entries. -/
def redInner (A : List (Nat × List Int)) : Bool :=
  (ScatterAdd.kept A).all fun a => (ScatterAdd.redStride A).natAbs ≤ (ScatterAdd.sstr a).natAbs

/-- **The calls that the compiled launch serves better than NumLean's loop** (measured,
`ai/notes/kernel_host_benchmarks.md`), on the normalised axes `A` of a call of `numel` indices: a destination
receives at least two contributions (`ScatterAdd.count`; an injective scatter-add is faster in NumLean's loop,
whose load-add-store per index the C compiler of the launch does not beat), and the loop of a work item reads
nearby entries or the source is below `2 ^ 21` entries (a work item that walks a large source with a large
stride misses the cache on every entry). -/
def serves (A : List (Nat × List Int)) (numel : Nat) : Bool :=
  decide (2 ≤ ScatterAdd.count A) && (decide (numel < 2 ^ 21) || redInner A)

/-- The part of `scatterAddAuto` from the threshold on: the normalisation of the axes, the plan and the decision.
A function of its own, not inlined, so that a call below the threshold computes none of it. -/
@[specialize] def scatterAddLarge (F : Family (fun p => (scatterRedN p).toKernel) R) {m n : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) : R^[m] :=
  let A := scatterAxes srcMap dstMap
  if hA : ScatterAdd.ok A = true then
    if serves A shape.numel then Ops.scatterRedWith F src srcMap dst dstMap A hA
    else ArrayType.tensorScatterAdd src srcMap dst dstMap
  else ArrayType.tensorScatterAdd src srcMap dst dstMap

/-- **The ordered scatter-add of the host**: NumLean's generic loop under the interpreter of Lean, below `thr`
indices, where the plan of the compiled launch does not apply and where the launch does not serve the call
(`serves`); the compiled launch through `F` otherwise. Equal to the generic loop
(`Host.Lemmas.scatterAddAuto_eq`). -/
@[inline] def scatterAddAuto (F : Family (fun p => (scatterRedN p).toKernel) R) (thr : Nat) {m n : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) : R^[m] :=
  if !nativeCode || shape.numel < thr then ArrayType.tensorScatterAdd src srcMap dst dstMap
  else scatterAddLarge F src srcMap dst dstMap

/-- The number of indices below which the scatter-add of `Float32` runs NumLean's loop. -/
def scatterAddThreshold32 : Nat := 256

/-- The number of indices below which the scatter-add of `Float64` runs NumLean's loop. -/
def scatterAddThreshold64 : Nat := 256

/-- **The ordered scatter-add of `Float32` on `Buffer Float32`**: `scatterAddAuto` with the compiled members of
`scatterRedN`. The code of the instance `instTensorScatterAddOpsBufferFloat32` (`Host/ScatterAddCode.lean`). -/
@[instance_reducible] def tensorScatterAddOpsAuto32 : TensorScatterAddOps (Buffer Float32) Float32 where
  tensorScatterAdd src srcMap dst dstMap := scatterAddAuto scatterRedN.host32 scatterAddThreshold32 src srcMap dst dstMap

/-- **The ordered scatter-add of `Float64` on `Buffer Float64`**: `scatterAddAuto` with the compiled members of
`scatterRedN`. The code of the instance `instTensorScatterAddOpsBufferFloat64` (`Host/ScatterAddCode.lean`). -/
@[instance_reducible] def tensorScatterAddOpsAuto64 : TensorScatterAddOps (Buffer Float64) Float64 where
  tensorScatterAdd src srcMap dst dstMap := scatterAddAuto scatterRedN.host64 scatterAddThreshold64 src srcMap dst dstMap

end NumLean.KernelLang.Host
