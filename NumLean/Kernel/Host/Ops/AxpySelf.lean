/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Ops.Update

/-!
# `tensorAxpySelf` as one compiled launch in place

`Host.Ops.axpySelf F a data srcMap dstMap hd h` is `Ops.axpySelf` (`Ops/Update.lean`) with the compiled
launch: `data[dst t] := a * data[src t] + data[dst t]` by **one launch in place** of the family `axpySelfN`,
whose compiled members are `F` (`axpySelfN.host32`, `axpySelfN.host64` of `Host/Lib/AxpySelf.lean`). Nothing is
gathered, and when nothing else holds `data` nothing is copied.

As in `Host.Ops.axpy`, the numbers of the launch are computed once (`axpySelfWith` takes the grid and the list
of the integers, `Env.ofList`), and for a shape of one axis of an extent other than `1` they are taken from the
layouts without normalising (`Layout.leafStride`, `Run/Layout.lean`; `Layout.Lemmas.one_grid2`,
`Layout.Lemmas.one_ints2`, `Run/LayoutLemmas.lean`).

The theorems are in `Host/Ops/AxpySelfLemmas.lean`: `Host.Ops.Lemmas.axpySelf_eq`, the compiled form is
`Ops.axpySelf` through any instance of `KernelOps R`.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {q : Rank} {shape : Shape q}

/-- The launch of `axpySelf` on the grid `g` and the integers `l` of the two layouts. -/
@[specialize] def axpySelfWith (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R) (data : R^[n])
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (g : Grid) (hg : g = Layout.grid2 srcMap dstMap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 srcMap dstMap) (team : Nat := 1) : R^[n] :=
  F.runInPlaceStoreKernel g.dims.length (a, Env.ofList l _) (AnyBuf.ofTensor data, ()) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Layout.Lemmas.posN_ints2_disj srcMap dstMap h))
    team

/-- `Ops.axpySelf` with the compiled launch: **`data[dst t] := a * data[src t] + data[dst t]` through two
disjoint layouts of any shape**, one launch in place, nothing gathered. The axes are normalised once, and not at
all for a shape of one axis. It is `Ops.axpySelf` (`Lemmas.axpySelf_eq`). -/
@[specialize] def axpySelf (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R) (data : R^[n])
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (team : Nat := 1) : R^[n] :=
  match q, shape, srcMap, dstMap, hd, h with
  | _, .leaf e, srcMap, dstMap, hd, h =>
    if he : e = 1 then
      axpySelfWith F a data srcMap dstMap hd h (Layout.grid2 srcMap dstMap) rfl
        ((Layout.offZ srcMap :: Axes.strides (Layout.axes2 srcMap dstMap) 0) ++
          (Layout.offZ dstMap :: Axes.strides (Layout.axes2 srcMap dstMap) 1)) rfl team
    else
      axpySelfWith F a data srcMap dstMap hd h ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid2 srcMap dstMap he)
        [Layout.offZ srcMap, Layout.leafStride srcMap, Layout.offZ dstMap, Layout.leafStride dstMap]
        (Layout.Lemmas.one_ints2 srcMap dstMap he) team
  | _, shape, srcMap, dstMap, hd, h =>
    let ax := Layout.axes2 srcMap dstMap
    axpySelfWith F a data srcMap dstMap hd h (Grid.ofAxes shape.numel ax (Layout.grid2 srcMap dstMap).n_eq) rfl
      ((Layout.offZ srcMap :: Axes.strides ax 0) ++ (Layout.offZ dstMap :: Axes.strides ax 1)) rfl team

end NumLean.KernelLang.Host.Ops
