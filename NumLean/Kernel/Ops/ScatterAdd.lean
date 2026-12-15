/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.ScatterRedLemmas
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Ops.ScatterAdd.PlanLemmas

/-!
# The ordered scatter-add as one launch: `scatterAdd`

`scatterAdd src srcMap dst dstMap h`: `dst[dstMap i] := dst[dstMap i] + src[srcMap i]` for the indices `i` of
the shape in their row-major order (repeated destinations allowed): **NumLean's `tensorScatterAdd`, bit for bit**,
as one launch in place of the store kernel `scatterRedN` (`Lib/ScatterRed.lean`), when the plan applies
(`h : ScatterAdd.ok (Layout.axes2 srcMap dstMap)`, `Ops/ScatterAdd/Plan.lean`; the normalised axes of the two
layouts, the source first):

* `scatterGrid A`: the launch, one work item per destination: the axes along which the destination moves
  (`ScatterAdd.kept`);
* `scatterInts A so do`: the integers of the launch: the offset and the strides of the destination on those axes,
  the same for the source, the extent and the source stride of the axis along which the destination does not
  move (`ScatterAdd.count`, `ScatterAdd.redStride`).

The plan applies when the destination does not move along at most one normalised axis (a broadcast along any
number of axes whose source entries are chained, or an injective destination) and moves injectively along the
others (`ScatterAdd.injCheck`). Each work item adds the contributions to its destination in the order of the
indices; no sort, no colouring, no atomic operation.

The theorems are in `Ops/ScatterAddLemmas.lean`, proved in `Ops/Internal/ScatterAdd.lean`:
**`Ops.Lemmas.toVector_scatterAdd`, the result is `Vector.tensorScatterAdd`**, in every model.

There are no theorems here.

Compiled counterpart: `Host.Ops.scatterRedWith` (`Host/ScatterAdd.lean`), joined by
`Host.Ops.Lemmas.scatterRedWith_eq`. The dispatch `Host.scatterAddAuto` runs it, or NumLean's loop when the plan
does not apply.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

/-- **The launch of the scatter-add**: one work item per destination, over the axes along which the destination
moves. -/
def scatterGrid (A : List (Nat × List Int)) : Grid := Grid.ofDims ((ScatterAdd.kept A).map (·.1))

/-- **The integers of the launch**: the offset `dOff` and the strides of the destination on the axes along which
it moves, the offset `sOff` and the strides of the source on them, the extent and the source stride of the axis
along which the destination does not move. -/
def scatterInts (A : List (Nat × List Int)) (sOff dOff : Int) : List Int :=
  dOff :: Axes.strides (ScatterAdd.kept A) 1 ++
    (sOff :: Axes.strides (ScatterAdd.kept A) 0 ++ [(ScatterAdd.count A : Int), ScatterAdd.redStride A])

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The ordered scatter-add through two layouts as one launch in place**: `dst[dstMap i] += src[srcMap i]` for
the indices `i` in their row-major order, when the plan applies (`h`). It is `Vector.tensorScatterAdd` on the
`Vector`s (`Ops.Lemmas.toVector_scatterAdd`). -/
@[jit_unfold]
def scatterAdd {m n : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m))
    (h : ScatterAdd.ok (Layout.axes2 srcMap dstMap) = true) : R^[m] :=
  (scatterRedN (scatterGrid (Layout.axes2 srcMap dstMap)).dims.length).runInPlace (K := scatterRedN.built _)
    (Env.ints (fun j => (scatterInts (Layout.axes2 srcMap dstMap) (Layout.offZ srcMap) (Layout.offZ dstMap)).getD j 0)
      _)
    (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) (scatterGrid (Layout.axes2 srcMap dstMap)) .here
    (Update.Lemmas.scatterRedN_independent _ _ _ _ _ _
      (ScatterAdd.Lemmas.posN_inj _ (ScatterAdd.Lemmas.injCheck_of_ok h) _ _))
    (Update.Lemmas.scatterRedN_inPlace _ _ _ _ _ _)

/-- `scatterAdd` on the axes `A` of the two layouts, which the caller has computed (`h`: the plan applies to them). It is
`scatterAdd` for `A = Layout.axes2 srcMap dstMap` (`Ops.Lemmas.scatterAddWith_eq`). -/
@[jit_unfold]
def scatterAddWith {m n : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m))
    (A : List (Nat × List Int)) (h : ScatterAdd.ok A = true) : R^[m] :=
  (scatterRedN (scatterGrid A).dims.length).runInPlace (K := scatterRedN.built _)
    (Env.ofList (scatterInts A (Layout.offZ srcMap) (Layout.offZ dstMap)) _)
    (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) (scatterGrid A) .here
    (by
      rw [KernelLang.Lemmas.ofList_eq]
      exact Update.Lemmas.scatterRedN_independent _ _ _ _ _ _
        (ScatterAdd.Lemmas.posN_inj _ (ScatterAdd.Lemmas.injCheck_of_ok h) _ _))
    (by
      rw [KernelLang.Lemmas.ofList_eq]
      exact Update.Lemmas.scatterRedN_inPlace _ _ _ _ _ _)

end NumLean.KernelLang.Ops
