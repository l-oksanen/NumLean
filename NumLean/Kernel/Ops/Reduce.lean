/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Reduce.ChunkLemmas
public import NumLean.Kernel.Lib.Reduce.LanesLemmas
public import NumLean.Kernel.Lib.Reduce.Run
public import NumLean.Kernel.Ops.Internal.ReduceImpl
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.Launch

/-!
# The sum and the dot product: `sumByLanes`, `dotByLanes`, `sumByChunks`, `dotByChunks`

The sum of the entries of `xs` that the layout `xmap : Layout shape h(n)` selects, and the dot product of the
entries of two layouts, for any shape: the arguments of NumLean's `tensorSum` and `tensorDot`. The result is
the entry `0` of a tensor of one entry. There is no plain form: **two strategies, which add in different orders**
(on floats they differ in the last bits; equal over `ℝ`; both have the rounding bounds of the class,
`Ring/RoundingLemmas.lean`):

| operation | strategy | who runs it |
|---|---|---|
| `sumByLanes G`, `dotByLanes G` | `G` groups of `256` lanes that walk the array with a large stride (`sumLanesN8`, `dotLanesN8`), their halving trees, then the sum of the `G` partial sums by one group (`sumPartialsNew`); **for one group that launch alone** | a device (`tensorRingOpsByLanes`) |
| `sumByChunks`, `dotByChunks` | one group of `16` lanes over consecutive entries (`sumChunkN4`, `dotChunkN4`, `Lib/Reduce/Chunk.lean`), one loop over the memory, and their halving tree | the host specification (`Host.tensorRingOpsSpec`), through `sumByChunksDense`, `dotByChunksDense` (`Ops/ReduceDense.lean`) |

```
   G = 1     x ──[ sumLanesN8, 1 group ]──▶ result                       one launch
   G > 1     x ──[ sumLanesN8, G groups ]──▶ G partial sums ──[ sumLanes8, 1 group ]──▶ result
```

All launch on the normalised axes of the shape (a contiguous layout of any rank is one axis), into fresh outputs
or tensors of zeros made here. The launches by lanes normalise the axes once and pass the integers as a list
(`Env.ofList`, `Layout.ints1List`, `Axes.axesIntsList`, `Run/Layout.lean`).
`sumPartialsByLanes G`, `dotPartialsByLanes G` are the first launches; `dotInts`: the integers of two layouts on
their normalised axes (`Layout.axes2`, `Layout.dims2`; `Ops/Internal/ReduceImpl.lean`).

In compiled code `sumByChunks` and `dotByChunks` are the same launches with the axes normalised once, and for a shape of one axis
on the operands themselves (`Internal.sumByChunksImpl`, `Internal.dotByChunksImpl`, `Ops/Internal/ReduceImpl.lean`), by the
`@[csimp]` equations `Lemmas.sumByChunks_eq_impl`, `Lemmas.dotByChunks_eq_impl`.

The theorems are in `Ops/ReduceLemmas.lean`, proved in `Ops/Internal/Reduce.lean`: over `ℝ` the four are NumLean's
`tensorSum` and `tensorDot` (`Lemmas.sumByLanes_eq_tensorSum`, `dotByLanes_eq_tensorDot`,
`sumByChunks_eq_tensorSum`, `dotByChunks_eq_tensorDot`), and the entries in every model.

There are no theorems here.

Compiled counterpart: `Host.Ops.sumByChunks`, `Host.Ops.dotByChunks` (`Host/Ops/Reduce.lean`), joined by
`Host.Ops.Lemmas.sumByChunks_eq`, `dotByChunks_eq`. The reductions by lanes have none: a device backend runs
them.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ## By lanes: a device -/

/-- The launch of the partial sums on the axes `d` and the integers `l` of the layout, into a fresh output. -/
@[jit_unfold]
def sumPartialsByLanesWith (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat)
    (_hd : d = Layout.dims1 xmap) (l : List Int) (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) : R^[G] :=
  (sumLanesN8 d.length).runNew ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ofList l _))
    (AnyBuf.ofTensor xs, ()) [G] G
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G)

/-- **The partial sums of the entries of a layout over `G` groups of `256` lanes, into a fresh output**:
every group stores its entry (`Kernel.runNew`). -/
@[jit_unfold]
def sumPartialsByLanes (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[G] :=
  let ax := Layout.axes1 xmap
  let d := ax.map (·.1)
  sumPartialsByLanesWith G xs xmap d rfl (Layout.ints1List d (Layout.offZ xmap) (Axes.strides ax 0))
    (Layout.Lemmas.ints1List_ints1 xmap)

/-- **The sum of the entries of a layout of any shape**, into fresh outputs: what NumLean's `tensorSum` takes.
One launch for one group; else the partial sums of `G` groups, then their sum by one group. The result is the
entry `0`. -/
@[jit_unfold]
def sumByLanes (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[1] :=
  if G = 1 then sumPartialsByLanes 1 xs xmap else sumPartialsNew 1 (sumPartialsByLanes G xs xmap)

/-- The launch of the partial dot products on the axes `d` and the integers `l` of the two layouts, into a
fresh output. -/
@[jit_unfold]
def dotPartialsByLanesWith (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (d : List Nat) (_hd : d = Layout.dims2 xmap ymap) (l : List Int)
    (_hl : (fun j => l.getD j 0) = dotInts xmap ymap) : R^[G] :=
  (dotLanesN8 d.length).runNew ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ofList l _))
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] G
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G)

/-- **The partial dot products of the entries of two layouts over `G` groups of `256` lanes, into a fresh
output**: every group stores its entry (`Kernel.runNew`). -/
@[jit_unfold]
def dotPartialsByLanes (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) : R^[G] :=
  let ax := Layout.axes2 xmap ymap
  let d := ax.map (·.1)
  dotPartialsByLanesWith G xs xmap ys ymap d rfl
    (Axes.axesIntsList d (Layout.offZ xmap :: Axes.strides ax 0 ++ Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- **The dot product of the entries of two layouts of any shape**, into fresh outputs: what NumLean's
`tensorDot` takes. One launch for one group; else the partial products of `G` groups, then their sum by one
group. The result is the entry `0`. -/
@[jit_unfold]
def dotByLanes (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) :
    R^[1] :=
  if G = 1 then dotPartialsByLanes 1 xs xmap ys ymap else sumPartialsNew 1 (dotPartialsByLanes G xs xmap ys ymap)

/-! ## By chunks: the host -/

/-- **The sum of the entries of a layout of any shape, in the order of the host**: what NumLean's `tensorSum`
takes. One launch over one group: `16` lanes over consecutive entries and their halving tree; the result is the
entry `0`. -/
@[jit_unfold]
def sumByChunks {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[1] :=
  (sumChunkN4 (Layout.dims1 xmap).length).run ((shape.numel : Int), Env.ints (Layout.ints1 xmap) _)
    (AnyBuf.ofTensor xs, ()) [1] (Tensor.replicate 0) (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1)

/-- The compiled code of `sumByChunks` is `Internal.sumByChunksImpl`: the same launch, the axes normalised once. -/
@[csimp] theorem Lemmas.sumByChunks_eq_impl : @sumByChunks = @Internal.sumByChunksImpl := by
  funext q shape R Rs _ Rt _ _ _ _ n xs xmap
  exact (Internal.sumByChunksImpl_eq xs xmap).symm

/-- **The dot product of the entries of two layouts of any shape, in the order of the host**: what NumLean's
`tensorDot` takes. One launch over one group: `16` lanes over consecutive entries, every product added by one
fused multiply-add, and their halving tree; the result is the entry `0`. -/
@[jit_unfold]
def dotByChunks {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) :
    R^[1] :=
  (dotChunkN4 (Layout.dims2 xmap ymap).length).run ((shape.numel : Int), Env.ints (dotInts xmap ymap) _)
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] (Tensor.replicate 0)
    (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1)

/-- The compiled code of `dotByChunks` is `Internal.dotByChunksImpl`: the same launch, the axes normalised once. -/
@[csimp] theorem Lemmas.dotByChunks_eq_impl : @dotByChunks = @Internal.dotByChunksImpl := by
  funext q shape R Rs _ Rt _ _ _ _ n m xs xmap ys ymap
  exact (Internal.dotByChunksImpl_eq xs xmap ys ymap).symm

end NumLean.KernelLang.Ops
