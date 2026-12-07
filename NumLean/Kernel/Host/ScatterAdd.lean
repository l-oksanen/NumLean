/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Float
public import NumLean.Kernel.Host.Lib.ScatterRed
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Host.Tuning.Built
public import NumLean.Kernel.Host.Extern.Par
public import NumLean.Kernel.Ops.ScatterAdd

/-!
# The ordered scatter-add of the host: a dispatch between NumLean's loop and the compiled launch

`TensorScatterAddOps` (`NumLean/Interface/TensorScatter.lean`) promises **the exact result**: on the `Vector`s,
`Vector.tensorScatterAdd`, whose additions into one destination are in the order of the indices. The compiled
launch `Ops.scatterAdd` (`Ops/ScatterAdd.lean`: one work item per destination, its contributions in order) has
that result bit for bit, so the dispatch below is **equal** to NumLean's generic instance
(`Host.Lemmas.scatterAddAuto_eq`, `Host/ScatterAddLemmas.lean`): only the code changes.

* `Host.Ops.scatterRedWith F src srcMap dst dstMap A hA`: the compiled launch on the normalised axes `A` (computed
  once by the caller), through the compiled members `F` of the family `scatterRedN`
  (`scatterRedN.host32`, `scatterRedN.host64`, `Host/Lib/ScatterRed.lean`);
* `Host.scatterAddAuto F thr`: **the dispatch**: NumLean's generic loop (`ArrayType.tensorScatterAdd`) under the
  below `thr` indices, and when the plan of the launch does not apply
  (`ScatterAdd.ok` of the normalised axes: more than one axis along which the destination does not move after
  the normalisation, or destination strides that `ScatterAdd.injCheck` does not accept), and for the calls the
  launch serves worse (`Host.serves`: an injective destination; a large source read across the cache); the
  compiled launch otherwise;
* the threshold of `Float32` and of `Float64`: the floor of the key `scatterAdd` in the tuning tables of this build
  (`Host.Tuning.current`, `Host/Tuning/Built.lean`), by default the measured threshold `Host.Tuning.thresholdsOne
  .scatterAdd` (`docs/performance/host.md`). The dispatch is equal to the generic loop for
  every threshold, so a tuning file changes its speed only;
* `Host.tensorScatterAddOpsAuto32 : TensorScatterAddOps (Buffer Float32) Float32` and
  `Host.tensorScatterAddOpsAuto64 : TensorScatterAddOps (Buffer Float64) Float64`: the structures. They are **the
  code** of the instances `instTensorScatterAddOpsBufferFloat32`, `instTensorScatterAddOpsBufferFloat64`
  (`Interface/Host/Float.lean`, the generic instance under a name), attached by `@[csimp]`
  (`Kernel/Host/CsimpSwaps.lean`), as for the tensor algebra of the complex scalars: the instance stays below the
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
`Ops.scatterAdd` with the compiled members `F` of `scatterRedN`, the integers of the launch from one list
(`Env.ofList`). It is `Ops.scatterAdd` when `A` is `Layout.axes2 srcMap dstMap`
(`Host.Ops.Lemmas.scatterRedWith_eq`). -/
@[specialize] def Ops.scatterRedWith (F : Family (fun p => (scatterRedN p).toKernel) R) {m n : Nat} (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (A : List (Nat × List Int))
    (hA : ScatterAdd.ok A = true) (team : Nat := 1) : R^[m] :=
  F.runInPlaceStoreKernel (scatterGrid A).dims.length
    (Env.ofList (scatterInts A (Layout.offZ srcMap) (Layout.offZ dstMap)) _)
    (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) (scatterGrid A) .here
    (by
      rw [KernelLang.Lemmas.ofList_eq]
      exact Update.Lemmas.scatterRedN_independent _ _ _ _ _ _
        (ScatterAdd.Lemmas.posN_inj _ (ScatterAdd.Lemmas.injCheck_of_ok hA) _ _))
    (by
      rw [KernelLang.Lemmas.ofList_eq]
      exact Update.Lemmas.scatterRedN_inPlace _ _ _ _ _ _)
    team

/-- The axis along which the destination does not move is the innermost axis of the source in memory: its source
stride is at most the source stride of every other axis. Then a work item of the launch reads consecutive or
nearby entries. -/
def redInner (A : List (Nat × List Int)) : Bool :=
  (ScatterAdd.kept A).all fun a => (ScatterAdd.redStride A).natAbs ≤ (ScatterAdd.sstr a).natAbs

/-- **The calls that the compiled launch serves better than NumLean's loop** (measured,
`docs/performance/host.md`), on the normalised axes `A` of a call of `numel` indices: a destination
receives at least two contributions (`ScatterAdd.count`; an injective scatter-add is faster in NumLean's loop,
whose load-add-store per index the C compiler of the launch does not beat), and the loop of a work item reads
nearby entries or the source is below `2 ^ 21` entries (a work item that walks a large source with a large
stride misses the cache on every entry). -/
def serves (A : List (Nat × List Int)) (numel : Nat) : Bool :=
  decide (2 ≤ ScatterAdd.count A) && (decide (numel < 2 ^ 21) || redInner A)

/-- The part of `scatterAddAuto` from the threshold on: the normalisation of the axes, the plan and the decision.
A function of its own, not inlined, so that a call below the threshold computes none of it. -/
@[specialize] def scatterAddLarge (F : Family (fun p => (scatterRedN p).toKernel) R) {m n : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m))
    (team : Nat → Nat := fun _ => 1) : R^[m] :=
  let A := Layout.axes2 srcMap dstMap
  let t := team shape.numel
  if hA : ScatterAdd.ok A = true then
    if serves A shape.numel || 1 < t then Ops.scatterRedWith F src srcMap dst dstMap A hA t
    else ArrayType.tensorScatterAdd src srcMap dst dstMap
  else ArrayType.tensorScatterAdd src srcMap dst dstMap

/-- **The ordered scatter-add of the host**: NumLean's generic loop below `thr`
indices, where the plan of the compiled launch does not apply and where the launch does not serve the call
(`serves`) and that one thread would run (`team`: the team word of a call of that many indices, `Host.teamPer`);
the compiled launch through `F` otherwise, on that team. Equal to the generic loop
(`Host.Lemmas.scatterAddAuto_eq`). -/
@[inline] def scatterAddAuto (F : Family (fun p => (scatterRedN p).toKernel) R) (thr : Nat) {m n : Nat}
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m))
    (team : Nat → Nat := fun _ => 1) : R^[m] :=
  if shape.numel < thr then ArrayType.tensorScatterAdd src srcMap dst dstMap
  else scatterAddLarge F src srcMap dst dstMap team

/-- **The ordered scatter-add of `Float32` on `Buffer Float32`**: `scatterAddAuto` with the compiled members of
`scatterRedN`. The code of the instance `instTensorScatterAddOpsBufferFloat32` (`Kernel/Host/CsimpSwaps.lean`). -/
@[instance_reducible] def tensorScatterAddOpsAuto32 : TensorScatterAddOps (Buffer Float32) Float32 where
  tensorScatterAdd src srcMap dst dstMap :=
    scatterAddAuto scatterRedN.host32 (Tuning.current.f32.floor .scatterAdd) src srcMap dst dstMap fun work =>
      teamPer (Tuning.current.f32.schedOf .axpy .fast).memory.floor
        (Tuning.current.f32.schedOf .axpy .fast).memory.max.word (Par.cap ()).toNat work

/-- **The ordered scatter-add of `Float64` on `Buffer Float64`**: `scatterAddAuto` with the compiled members of
`scatterRedN`. The code of the instance `instTensorScatterAddOpsBufferFloat64` (`Kernel/Host/CsimpSwaps.lean`). -/
@[instance_reducible] def tensorScatterAddOpsAuto64 : TensorScatterAddOps (Buffer Float64) Float64 where
  tensorScatterAdd src srcMap dst dstMap :=
    scatterAddAuto scatterRedN.host64 (Tuning.current.f64.floor .scatterAdd) src srcMap dst dstMap fun work =>
      teamPer (Tuning.current.f64.schedOf .axpy .fast).memory.floor
        (Tuning.current.f64.schedOf .axpy .fast).memory.max.word (Par.cap ()).toNat work

end NumLean.KernelLang.Host
