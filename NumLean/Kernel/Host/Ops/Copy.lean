/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.TensorType
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Host.Lib.Update
public import NumLean.Kernel.Ops.UpdateLemmas

/-!
# `TensorType` of the host: `copySlice` by the compiled launch

`TensorType` (`NumLean/Interface/TensorType.lean`) moves data, so its laws are exact and every implementation has
the same result. Here:

* `Host.Ops.copySlice F`: `Ops.copySlice` (`Ops/Update.lean`, one launch in place of `updN .set`) with the
  compiled members `F` (`updN.set.host32`, `updN.set.host64`): `Host.Ops.update .set F 0`, the axes normalised
  once;
* `Host.copySliceAuto F thr`: **the dispatch of `copySlice`**: NumLean's loop (`ArrayType.copySlice`: one `memcpy`
  when both layouts are contiguous, a strided walk otherwise) below `thr` entries
  and when the normalised axes of the two layouts are one axis (NumLean's `memcpy` or strided loop is as fast or
  faster); the compiled launch otherwise.

The structures `TensorType (Buffer R)` that use it are in `Host/CopyAuto.lean`; the theorems (the launch is
`Ops.copySlice`, the dispatch is NumLean's loop) are in `Host/Ops/CopyLemmas.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor KernelLang.Ops

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **`copySlice` compiled**: `update .set` with the compiled members `F`, the axes of the two layouts normalised
once. -/
@[specialize] def Ops.copySlice (F : Family (fun r => (updN .set r).toKernel) R) {n m : Nat} (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) : R^[m] :=
  Ops.update .set F 0 src srcMap dst dstMap hdst

/-- **The `copySlice` of the host**: NumLean's loop below `thr` entries and when the
normalised axes of the two layouts are one axis (two contiguous layouts: one `memcpy`; a strided vector: NumLean's
strided loop is as fast); the compiled launch otherwise (a transpose, a block of a matrix: faster than NumLean's
loop, `docs/performance/host.md`). `team`: the team word of a copy of that many entries (`Host.teamPer`);
a copy that several threads would run takes the compiled launch on that team even for one axis. Equal to NumLean's
loop (`Host.Lemmas.copySliceAuto_eq`). -/
@[inline] def copySliceAuto (F : Family (fun r => (updN .set r).toKernel) R) (thr : Nat) {n m : Nat} (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective)
    (team : Nat → Nat := fun _ => 1) : R^[m] :=
  if shape.numel < thr then ArrayType.copySlice src srcMap dst dstMap hdst
  else
    let ax := Layout.axes2 srcMap dstMap
    let t := team shape.numel
    if ax.length < 2 && t ≤ 1 then ArrayType.copySlice src srcMap dst dstMap hdst
    else
      Ops.updateWith .set F 0 src srcMap dst dstMap hdst (Grid.ofAxes shape.numel ax (Layout.grid2 srcMap dstMap).n_eq) rfl
        ((Layout.offZ srcMap :: Axes.strides ax 0) ++ (Layout.offZ dstMap :: Axes.strides ax 1)) rfl t

end NumLean.KernelLang.Host
