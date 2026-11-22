module

public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.Once
public import NumLean.Kernel.Ops.Reduce

/-!
# The sum and the dot product into fresh outputs, with one launch for one group

`sumR` and `dotR` (`Ops/Reduce.lean`, `Ops/Gemv.lean`) are two launches whatever the number of groups, into two
tensors of zeros they are given, with the axes of the layouts normalised once per integer parameter. Here:

* `sumPartialsD G xs xmap`, `dotPartialsD G xs xmap ys ymap`: the first launches into **fresh outputs**
  (`Kernel.runNew`: no tensor of zeros; every group stores its entry), with the numbers of the launch computed
  once (`Env.ofList`); they are `sumPartialsR`, `dotPartialsR` for any tensor of zeros
  (`Ops.Lemmas.sumPartialsD_eq`, `dotPartialsD_eq`);
* `sumD G xs xmap`, `dotD G xs xmap ys ymap`: **for one group, that launch alone**: the value of the one group is
  the result (its `2 ^ 8` lanes cover all the entries, and their halving tree adds them); for another number of
  groups, the two launches of `sumR`, `dotR`, into fresh outputs.

```
   G = 1     x ──[ sumLanesN8, 1 group ]──▶ result                       one launch
   G > 1     x ──[ sumLanesN8, G groups ]──▶ G partial sums ──[ sumLanes8, 1 group ]──▶ result
```

With one group the second launch of `sumR` would add the one partial sum to `255` zeros: `sumD` is not `sumR`
bit for bit there in every model (an addition of a zero may change the sign of a zero), and it is `sumR` for the
other numbers of groups (`Ops.Lemmas.sumD_eq_sumR`). Its own theorems: over `ℝ` it is NumLean's `tensorSum`
(`Ops.Lemmas.sumD_eq_tensorSum`), and it has the rounding bound of the class for every number of groups
(`Ops.Internal.sumD_error_le`, `Ring/Internal/RoundingD.lean`); the same for `dotD`.

The theorems are in `Ops/ReduceDLemmas.lean`, proved in `Ops/Internal/ReduceD.lean`.

Proof obligations kept here: `Lemmas.layoutListD_ints1` (the list of the integers of a layout has the entries
`Layout.ints1`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

/-- The integers of one layout on the axes `d` (`Axes.layoutInts`, `Layout.ints1`), as a list: the row-major
strides of the axes, their extents, the offset and the strides of the layout. -/
def layoutListD (d : List Nat) (off : Int) (strs : List Int) : List Int :=
  ((List.range d.length).map fun k => ((axisStride d d.length k : Nat) : Int)) ++
    ((d.map fun e => ((e : Nat) : Int)) ++ off :: strs)

/-- The integers of the axes `d` followed by `tail` (`Axes.axesInts`), as a list. -/
def axesListD (d : List Nat) (tail : List Int) : List Int :=
  ((List.range d.length).map fun k => ((axisStride d d.length k : Nat) : Int)) ++
    ((d.map fun e => ((e : Nat) : Int)) ++ tail)

/-- The list of the integers of a layout on its normalised axes has the entries `Layout.ints1`. (Proof obligation
of the launches that read a layout by row-major positions.) -/
theorem Lemmas.layoutListD_ints1 {n : Nat} (l : Layout shape h(n)) :
    (fun j => (layoutListD ((Layout.axes1 l).map (·.1)) (Layout.offZ l) (Axes.strides (Layout.axes1 l) 0)).getD j 0)
      = Layout.ints1 l := rfl

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The launch of the partial sums on the axes `d` and the integers `l` of the layout, into a fresh output. -/
def sumPartialsWithD (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat)
    (_hd : d = Layout.dims1 xmap) (l : List Int) (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) : R^[G] :=
  (sumLanesN8 d.length).runNew ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ofList l _))
    (AnyBuf.ofTensor xs, ()) [G] G
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G)

/-- **The partial sums of the entries of a layout over `G` groups of `256` lanes, into a fresh output**:
`sumPartialsR` for any tensor of zeros (`Ops.Lemmas.sumPartialsD_eq`). -/
def sumPartialsD (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[G] :=
  let ax := Layout.axes1 xmap
  let d := ax.map (·.1)
  sumPartialsWithD G xs xmap d rfl (layoutListD d (Layout.offZ xmap) (Axes.strides ax 0))
    (Lemmas.layoutListD_ints1 xmap)

/-- **The sum of the entries of a layout of any shape**, into fresh outputs: what NumLean's `tensorSum` takes.
One launch for one group; else the partial sums of `G` groups, then their sum by one group. The result is the
entry `0`. -/
def sumD (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[1] :=
  if G = 1 then sumPartialsD 1 xs xmap else sumPartialsNew 1 (sumPartialsD G xs xmap)

/-- The launch of the partial dot products on the axes `d` and the integers `l` of the two layouts, into a
fresh output. -/
def dotPartialsWithD (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (d : List Nat) (_hd : d = dotDims xmap ymap) (l : List Int)
    (_hl : (fun j => l.getD j 0) = dotInts xmap ymap) : R^[G] :=
  (dotLanesN8 d.length).runNew ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ofList l _))
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] G
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G)

/-- **The partial dot products of the entries of two layouts over `G` groups of `256` lanes, into a fresh
output**: `dotPartialsR` for any tensor of zeros (`Ops.Lemmas.dotPartialsD_eq`). -/
def dotPartialsD (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) : R^[G] :=
  let ax := dotAxes xmap ymap
  let d := ax.map (·.1)
  dotPartialsWithD G xs xmap ys ymap d rfl
    (axesListD d (Layout.offZ xmap :: Axes.strides ax 0 ++ Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- **The dot product of the entries of two layouts of any shape**, into fresh outputs: what NumLean's
`tensorDot` takes. One launch for one group; else the partial products of `G` groups, then their sum by one
group. The result is the entry `0`. -/
def dotD (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) :
    R^[1] :=
  if G = 1 then dotPartialsD 1 xs xmap ys ymap else sumPartialsNew 1 (dotPartialsD G xs xmap ys ymap)

end NumLean.KernelLang.Ops
