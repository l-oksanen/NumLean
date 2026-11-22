module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.ReduceChunkLemmas
public import NumLean.Kernel.Lib.ReduceNLemmas
public import NumLean.Kernel.Lib.ReduceRun
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.Tensor

/-!
# `tensorSum` and `tensorDot` through NumLean's layouts of any rank

The sum of the entries of `xs` that the layout `xmap : Layout shape h(n)` selects, and the dot product of the
entries of two layouts, for **any shape**: the arguments of NumLean's `tensorSum` and `tensorDot`. The result is
the entry `0` of a tensor of one entry. Two strategies, which add in different orders (on floats they differ in
the last bits; both have the rounding bounds of the class, `Ring/RoundingLemmas.lean`):

| operation | strategy | who runs it |
|---|---|---|
| `sumByLanes G`, `dotByLanes G` | `G` groups of `256` lanes that walk the array with a large stride (`sumLanesN8`, `dotLanesN8`), their halving trees, then the sum of the `G` partial sums by one group (`sumPartialsNew`); **for one group that launch alone** | a device (`tensorRingOpsOfKernels`) |
| `sumByChunks`, `dotByChunks` | one group of `16` lanes over consecutive entries (`sumChunkN4`, `dotChunkN4`, `Lib/ReduceChunk.lean`), one loop over the memory, and their halving tree | the host (`Host.tensorRingOpsModel`, compiled in `Host/ReduceFast.lean`) |

```
   G = 1     x ──[ sumLanesN8, 1 group ]──▶ result                       one launch
   G > 1     x ──[ sumLanesN8, G groups ]──▶ G partial sums ──[ sumLanes8, 1 group ]──▶ result
```

All launch on the normalised axes of the shape (a contiguous layout of any rank is one axis), into fresh outputs
or tensors of zeros made here, with the numbers of the launch computed once (`Env.ofList`, `layoutList`,
`axesList` of `Ops/Axpy.lean`). `sumPartialsByLanes G`, `dotPartialsByLanes G` are the first launches; `dotAxes`,
`dotDims`, `dotInts`: the normalised axes and the integers of two layouts.

The theorems are in `Ops/ReduceLemmas.lean`, proved in `Ops/Internal/Reduce.lean`: over `ℝ` the four are NumLean's
`tensorSum` and `tensorDot` (`Lemmas.sumByLanes_eq_tensorSum`, `dotByLanes_eq_tensorDot`,
`sumByChunks_eq_tensorSum`, `dotByChunks_eq_tensorDot`), and the entries in every model.

No theorem is kept here: the proofs the launches take are `Reduce.Lemmas.sumN_independent`, `dotN_independent`,
`sumChunkN_independent`, `dotChunkN_independent` (`Lib/`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

/-- The normalised axes of the shape for the two layouts of a dot product. -/
def dotAxes {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : List (Nat × List Int) :=
  Axes.normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap]

/-- The extents of the normalised axes of a dot product. -/
def dotDims {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : List Nat :=
  (dotAxes xmap ymap).map (·.1)

/-- The integers of `dotLanesN` for two layouts: the axes, then the layout of `x` and the layout of `y`. -/
def dotInts {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : Nat → Int :=
  Axes.axesInts (dotDims xmap ymap)
    (Layout.offZ xmap :: Axes.strides (dotAxes xmap ymap) 0 ++ Layout.offZ ymap :: Axes.strides (dotAxes xmap ymap) 1)

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ## By lanes: a device -/

/-- The launch of the partial sums on the axes `d` and the integers `l` of the layout, into a fresh output. -/
def sumPartialsByLanesWith (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat)
    (_hd : d = Layout.dims1 xmap) (l : List Int) (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) : R^[G] :=
  (sumLanesN8 d.length).runNew ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ofList l _))
    (AnyBuf.ofTensor xs, ()) [G] G
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G)

/-- **The partial sums of the entries of a layout over `G` groups of `256` lanes, into a fresh output**:
every group stores its entry (`Kernel.runNew`). -/
def sumPartialsByLanes (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[G] :=
  let ax := Layout.axes1 xmap
  let d := ax.map (·.1)
  sumPartialsByLanesWith G xs xmap d rfl (layoutList d (Layout.offZ xmap) (Axes.strides ax 0))
    (Lemmas.layoutList_ints1 xmap)

/-- **The sum of the entries of a layout of any shape**, into fresh outputs: what NumLean's `tensorSum` takes.
One launch for one group; else the partial sums of `G` groups, then their sum by one group. The result is the
entry `0`. -/
def sumByLanes (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[1] :=
  if G = 1 then sumPartialsByLanes 1 xs xmap else sumPartialsNew 1 (sumPartialsByLanes G xs xmap)

/-- The launch of the partial dot products on the axes `d` and the integers `l` of the two layouts, into a
fresh output. -/
def dotPartialsByLanesWith (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (d : List Nat) (_hd : d = dotDims xmap ymap) (l : List Int)
    (_hl : (fun j => l.getD j 0) = dotInts xmap ymap) : R^[G] :=
  (dotLanesN8 d.length).runNew ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ofList l _))
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] G
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G)

/-- **The partial dot products of the entries of two layouts over `G` groups of `256` lanes, into a fresh
output**: every group stores its entry (`Kernel.runNew`). -/
def dotPartialsByLanes (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) : R^[G] :=
  let ax := dotAxes xmap ymap
  let d := ax.map (·.1)
  dotPartialsByLanesWith G xs xmap ys ymap d rfl
    (axesList d (Layout.offZ xmap :: Axes.strides ax 0 ++ Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- **The dot product of the entries of two layouts of any shape**, into fresh outputs: what NumLean's
`tensorDot` takes. One launch for one group; else the partial products of `G` groups, then their sum by one
group. The result is the entry `0`. -/
def dotByLanes (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) :
    R^[1] :=
  if G = 1 then dotPartialsByLanes 1 xs xmap ys ymap else sumPartialsNew 1 (dotPartialsByLanes G xs xmap ys ymap)

/-! ## By chunks: the host -/

/-- **The sum of the entries of a layout of any shape, in the order of the host**: what NumLean's `tensorSum`
takes. One launch over one group: `16` lanes over consecutive entries and their halving tree; the result is the
entry `0`. -/
def sumByChunks {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[1] :=
  (sumChunkN4 (Layout.dims1 xmap).length).run ((shape.numel : Int), Env.ints (Layout.ints1 xmap) _)
    (AnyBuf.ofTensor xs, ()) [1] (Tensor.replicate 0) (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1)

/-- **The dot product of the entries of two layouts of any shape, in the order of the host**: what NumLean's
`tensorDot` takes. One launch over one group: `16` lanes over consecutive entries, every product added by one
fused multiply-add, and their halving tree; the result is the entry `0`. -/
def dotByChunks {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) :
    R^[1] :=
  (dotChunkN4 (dotDims xmap ymap).length).run ((shape.numel : Int), Env.ints (dotInts xmap ymap) _)
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] (Tensor.replicate 0)
    (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1)

end NumLean.KernelLang.Ops
