/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Float
public import NumLean.Interface.Host.TensorType
public import NumLean.Kernel.Host.Jit.KernelOps
public import NumLean.Kernel.Host.Precompiled
public import NumLean.Kernel.Host.Team
public import NumLean.Kernel.Ops.UpdateLemmas

/-!
# `TensorType` of the host

* `Host.copySliceAuto thr`: the dispatch of `copySlice`: NumLean's loop for a small call or one axis, the launch of
  `Ops.copySlice` (`Ops/Update.lean`) otherwise;
* `Host.tensorTypeAuto thr : TensorType (Buffer R)`: NumLean's generic `TensorType` (`Internal.instTensorTypeKs`)
  with that `copySlice`, and its laws;
* `Host.tensorTypeAuto32`, `tensorTypeAuto64`: at `Float32`, `Float64`, with the floor of the key `copySlice` in the tuning
  tables of this build (`Host.Tuning.current`; by
  default the measured threshold `Host.Tuning.thresholdsOne .copySlice`, `Host/Tuning.lean`; the dispatch is
  equal to NumLean's loop for every threshold, so a tuning file changes its speed only). They are **the code** of
  the instances `instTensorTypeBufferFloat32`, `instTensorTypeBufferFloat64` (`Interface/Host/Float.lean`),
  attached by `@[csimp]` (`Kernel/Host/CsimpSwaps.lean`; the equality: `Host/CopyAutoLemmas.lean`).

The other methods (`copyGather`, `copySliceSelf`, `swapSliceSelf`) are NumLean's loops. Proof obligations kept here, for the
dispatch and the laws of `tensorTypeAuto`: `Host.Lemmas.copySliceWith_eq_loop`, `Host.Lemmas.copySliceAuto_eq`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

section

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The launch of `copySlice` on the axes `ax` of its two layouts, which the caller has computed (`hax`). -/
@[jit_unfold] def copySliceWith {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) (ax : List (Nat × List Int))
    (hax : ax = Layout.axes2 srcMap dstMap) : R^[m] :=
  Ops.Internal.updateWith .set 0 src srcMap dst dstMap hdst
    (Grid.ofAxes shape.numel ax (by subst hax; exact (Layout.grid2 srcMap dstMap).n_eq)) (by subst hax; rfl)
    ((Layout.offZ srcMap :: Axes.strides ax 0) ++ (Layout.offZ dstMap :: Axes.strides ax 1)) (by subst hax; rfl)

/-- The launch of `copySlice` is NumLean's loop. (Proof obligation of `copySliceAuto`.) -/
theorem Lemmas.copySliceWith_eq_loop {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) (ax : List (Nat × List Int))
    (hax : ax = Layout.axes2 srcMap dstMap) :
    copySliceWith src srcMap dst dstMap hdst ax hax = ArrayType.copySlice src srcMap dst dstMap hdst := by
  apply Tensor.Lemmas.toVector_injective
  refine (congrArg Tensor.toVector (Ops.Internal.updateWith_eq .set 0 src srcMap dst dstMap hdst _ _ _ _)).trans ?_
  refine (KernelLang.Ops.Lemmas.toVector_copySlice src srcMap dst dstMap hdst).trans ?_
  exact (Tensor.Lemmas.toVector_ofVector _).symm

/-- The part of `copySliceAuto` from the threshold on. Whether this process has several threads (`Host.Par.many`) decides between
two equal results. -/
@[specialize, jit_unfold] def copySliceLarge {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) (worth : Nat → Bool := fun _ => false) : R^[m] :=
  let ax := Layout.axes2 srcMap dstMap
  (Par.many ()).lift
    (fun many =>
      if ax.length < 2 && !(worth shape.numel && many) then ArrayType.copySlice src srcMap dst dstMap hdst
      else copySliceWith src srcMap dst dstMap hdst ax rfl)
    (by intro a b; simp only [Lemmas.copySliceWith_eq_loop, ite_self])

/-- **The `copySlice` of the host**: NumLean's loop below `thr` entries and when the
normalised axes of the two layouts are one axis (two contiguous layouts: one `memcpy`; a strided vector: NumLean's
strided loop is as fast); the launch of `Ops.copySlice` otherwise (a transpose, a block of a matrix: faster than NumLean's
loop, `docs/performance/host.md`). `worth`: whether a copy of that many entries may be worth a team (`Host.teamWorth`); one that
several threads would run takes the launch even for one axis. Equal to NumLean's loop (`Host.Lemmas.copySliceAuto_eq`). -/
@[inline, jit_unfold] def copySliceAuto (thr : Nat) {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) (worth : Nat → Bool := fun _ => false) : R^[m] :=
  if shape.numel < thr then ArrayType.copySlice src srcMap dst dstMap hdst
  else copySliceLarge src srcMap dst dstMap hdst worth

/-- **The `copySlice` of the host is NumLean's loop.** -/
theorem Lemmas.copySliceAuto_eq (thr : Nat) {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) {worth : Nat → Bool} :
    copySliceAuto thr src srcMap dst dstMap hdst worth = ArrayType.copySlice src srcMap dst dstMap hdst := by
  unfold copySliceAuto copySliceLarge
  split
  · rfl
  · induction Par.many () using Trunc.ind with
    | _ many => simp only [Trunc.lift_mk, Lemmas.copySliceWith_eq_loop, ite_self]

end

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nb : Nat} [ByteRepr R nb]
  [NeZero nb] [HasDefaultFlatRepr R (Buffer R)] [KernelOps R]

/-- **The data movement of the host**: NumLean's generic `TensorType`, with `copySlice` by the launch where it serves. -/
@[instance_reducible, inline, jit_unfold] def tensorTypeAuto (thr : Nat) (worth : Nat → Bool := fun _ => false) :
    TensorType (Buffer R) where
  copyGather := ArrayType.copyGather
  toVector_copyGather := ArrayType.toVector_copyGather
  copySlice src srcMap dst dstMap hdst := copySliceAuto thr src srcMap dst dstMap hdst worth
  toVector_copySlice src srcMap dst dstMap hdst := by
    rw [Lemmas.copySliceAuto_eq]
    exact Tensor.Lemmas.toVector_ofVector _
  copySliceSelf := ArrayType.copySliceSelf
  toVector_copySliceSelf _ _ _ _ _ := Tensor.Lemmas.toVector_ofVector _
  swapSliceSelf := ArrayType.swapSliceSelf
  toVector_swapSliceSelf _ _ _ _ _ _ := Tensor.Lemmas.toVector_ofVector _

-- the kernels that the methods launch are compiled in `Host/Precompiled.lean`
set_option linter.numlean.jitSites false in
/-- **The data movement of `Float32` on the host.** The code of the instance `instTensorTypeBufferFloat32`. -/
@[instance_reducible] def tensorTypeAuto32 : TensorType (Buffer Float32) :=
  tensorTypeAuto (Tuning.current.f32.floor .copySlice) (teamWorth (Tuning.current.f32.schedOf .axpy .fast).memory)

-- the kernels that the methods launch are compiled in `Host/Precompiled.lean`
set_option linter.numlean.jitSites false in
/-- **The data movement of `Float64` on the host.** The code of the instance `instTensorTypeBufferFloat64`. -/
@[instance_reducible] def tensorTypeAuto64 : TensorType (Buffer Float64) :=
  tensorTypeAuto (Tuning.current.f64.floor .copySlice) (teamWorth (Tuning.current.f64.schedOf .axpy .fast).memory)

end NumLean.KernelLang.Host
