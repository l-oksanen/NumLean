/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Axes

/-!
# The plan of the ordered scatter-add: which entries add into which destination

A scatter-add through two layouts of one shape (`TensorScatterAddOps`, `NumLean/Interface/TensorScatter.lean`) adds
`src[srcMap i]` into `dst[dstMap i]` for the indices `i` of the shape in their row-major order; a destination that
several indices reach receives their contributions in that order. On the normalised axes of the two layouts
(`Axes.normOf`: an axis is its extent and its two strides, the source's first) the indices of the shape are the
positions on the axes, and the axes split in two:

* the axes **along which the destination moves** (`ScatterAdd.kept`: destination stride `≠ 0`);
* the axes **along which it does not** (`ScatterAdd.red`: destination stride `0`). The indices that differ only
  there reach the same destination.

When there is at most one axis of the second kind, and the destination strides of the first kind place different
indices at different entries (`ScatterAdd.injCheck`, a sufficient condition decided on the extents and strides),
the indices that reach the destination of `u` (indices `u` on the axes of the first kind) are exactly the
positions `u` with `t` on the axis of the second kind, for `t = 0, 1, …, T - 1` in this order
(`ScatterAdd.count`, `ScatterAdd.redStride`). So **one work item per destination adds its contributions in
order**, with no sort and no colouring, and the result is the reference bit for bit: this is the kernel
`scatterRedN` (`Lib/ScatterRed.lean`).

* `ScatterAdd.dstr a`, `ScatterAdd.sstr a`: the destination and the source stride of an axis;
* `ScatterAdd.kept A`, `ScatterAdd.red A`, `ScatterAdd.keptDig A ds`: the axes of the two kinds, and the indices
  along the axes of the first kind of the indices `ds`;
* `ScatterAdd.count A`, `ScatterAdd.redStride A`: the extent and the source stride of the axis of the second kind
  (`1` and `0` without one);
* `ScatterAdd.InBox dims u`: `u` are indices along axes of the extents `dims`;
* `ScatterAdd.nestedDesc`, `ScatterAdd.injCheck`: the strides of every axis exceed the largest position reachable
  along the axes after it (or, for `injCheck`, before it): then the positions of the indices of the axes are
  different (`ScatterAdd.Lemmas.dot_inj`).

* `ScatterAdd.ok A`: the plan applies: at most one axis of the second kind, and `injCheck` of the axes of the
  first kind. It is the hypothesis of `Ops.scatterAdd` (`Ops/ScatterAdd.lean`).

The theorems are in `Ops/ScatterAdd/PlanLemmas.lean`, proved in `Ops/Internal/ScatterAdd/Plan.lean`. There are no
theorems here.

Compiled counterpart: none of its own. The compiled launch `Host.Ops.scatterRedWith` and the dispatch
`Host.scatterAddAuto` (`Host/ScatterAdd.lean`) decide with the same `ScatterAdd.ok`.
-/

@[expose] public section

namespace NumLean.KernelLang.ScatterAdd

/-- The source stride of an axis (the first of its strides). -/
def sstr (a : Nat × List Int) : Int := a.2.getD 0 0

/-- The destination stride of an axis (the second of its strides). -/
def dstr (a : Nat × List Int) : Int := a.2.getD 1 0

/-- The axes along which the destination moves. -/
def kept (A : List (Nat × List Int)) : List (Nat × List Int) := A.filter fun a => dstr a ≠ 0

/-- The axes along which the destination does not move. -/
def red (A : List (Nat × List Int)) : List (Nat × List Int) := A.filter fun a => dstr a = 0

/-- The indices along the axes along which the destination moves, of the indices `ds` along all the axes. -/
def keptDig : List (Nat × List Int) → List Nat → List Nat
  | a :: A, d :: ds => if dstr a ≠ 0 then d :: keptDig A ds else keptDig A ds
  | _, _ => []

/-- The extent of the axis along which the destination does not move, `1` without one. -/
def count (A : List (Nat × List Int)) : Nat := ((red A).head?.map (·.1)).getD 1

/-- The source stride of the axis along which the destination does not move, `0` without one. -/
def redStride (A : List (Nat × List Int)) : Int := ((red A).head?.map sstr).getD 0

/-- The indices `u` are indices along axes of the extents `dims`: as many, each below its extent. -/
def InBox (dims u : List Nat) : Prop := List.Forall₂ (fun d e => d < e) u dims

/-- The largest position along axes `(extent, stride)` of nonnegative strides: `∑ (extent - 1) * stride`. -/
def span : List (Nat × Int) → Int
  | [] => 0
  | (e, s) :: rest => ((e : Int) - 1) * s + span rest

/-- Every stride is positive and exceeds the largest position along the axes after it. -/
def nestedDesc : List (Nat × Int) → Bool
  | [] => true
  | (_, s) :: rest => decide (0 < s) && decide (span rest < s) && nestedDesc rest

/-- **A sufficient condition for different indices along the axes `(extent, stride)` to have different
positions**: `nestedDesc` of the axes or of the axes in the reverse order (row-major-like or column-major-like
strides, with any padding). -/
def injCheck (l : List (Nat × Int)) : Bool := nestedDesc l || nestedDesc l.reverse

/-- The extents and the destination strides of the axes along which the destination moves. -/
def keptAxes (A : List (Nat × List Int)) : List (Nat × Int) := (kept A).map fun a => (a.1, dstr a)

/-- **The plan of the ordered scatter-add applies to the axes `A`**: at most one axis along which the destination
does not move, and the destination strides of the others pass `injCheck`. -/
def ok (A : List (Nat × List Int)) : Bool := decide ((red A).length ≤ 1) && injCheck (keptAxes A)

end NumLean.KernelLang.ScatterAdd
