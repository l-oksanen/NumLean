/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple.RangeLemmas
public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# NumLean's layouts as launches over axes

A layout `Layout shape h(m)` of NumLean places the indices of `shape` (of any rank) in flat storage of `m`
entries: an offset and one stride per axis. A kernel over the axes of `shape` takes it as integers. The helpers
are general: the operations of `Ops/`, the host code of `Host/` and the complex operations of `Complex/` use them.

* `Grid.ofShape shape`: the launch over all the indices of `shape`: its axes are the leaves of `shape`, and the
  work item `i` is the index at the row-major position `i` (NumLean's `fromFin`);
* `Layout.offZ l`, `Layout.strsZ l`: the offset and the strides of the layout, as integers of a kernel;
* `Layout.axes1 l`, `Layout.dims1 l`, `Layout.grid1 l`: the normalised axes of the shape for one layout
  (`Axes.normOf`: axes of extent `1` dropped, chained axes merged), their extents, and the launch over them;
  `Layout.axes2 xl yl`, `Layout.dims2 xl yl`, `Layout.grid2 xl yl`: the same for two layouts of one shape (an
  update, a dot product);
* `Layout.ints1 l`: the integers of the layout on its normalised axes for `Expr.posAt` (the row-major strides,
  the extents, the offset and the strides: `Axes.layoutInts`); `Layout.ints0 l`: the offset and the strides for
  `Expr.layoutPos` at the position of the work item; `Layout.ints2 xl yl`: the offset and the strides of two
  layouts on their normalised axes, the first layout then the second;
* `Layout.leafStride l` (a vector), `Layout.rowStride l`, `Layout.colStride l` (a matrix): the strides of a layout
  of one or two axes, read without building a list: the entry `k` of a vector is at `offZ + k * leafStride`, the
  entry `(i, j)` of a matrix at `offZ + i * rowStride + j * colStride` (`Layout.Lemmas.pos_vec`, `pos_mat`);

## Row-major layouts

Predicates decided by a walk over the strides, which builds no list:

* `Layout.plain l`: **the layout is the row-major one from position `0`**: the entry of an index is at its
  row-major position (`Layout.Lemmas.pos_plain`). An operand with a plain layout is read as it is, without a
  gather (`Ops.operandD`, `Host.Ops.rowMajorBuf`);
* `Layout.isRowMajor l`: the layout has the row-major strides of its shape, from any offset: its entries are
  consecutive memory (the class `fast` of a dispatch, `Host/Dispatch.lean`);
* `Layout.rowGo`: the walk; `Layout.rowStridesAcc`, `Layout.rowMajorStrides` (with `Axes.rowStrides`,
  `IR/Axes.lean`): its specification.

## The numbers of a launch, computed once

For the run-time bodies of the operations, which normalise the axes once and pass the numbers as a grid and a
list: `Env.ofList` (integer parameters from a list), `Grid.ofAxes` (the grid over axes that are already
normalised), `Layout.ints1List` and `Axes.axesIntsList` (`Layout.ints1` and `Axes.axesInts` as lists).

## Theorems

That the position `Expr.layoutPos` computes for the work item `i` is the entry the layout sends that index to:
`Axes.Lemmas.layout_pos` (`Run/LayoutLemmas.lean`). The theorems are in `Run/LayoutLemmas.lean`, in the
namespaces `Layout.Lemmas` and `Axes.Lemmas`; the proof of the walk is in `Run/Internal/Layout.lean`.

Proof obligation kept here: `Lemmas.axesSize_eq_prod` (the number of work items of `Grid.ofShape` and
`Layout.grid1` is the product of their axes, with `HTuple.Lemmas.numel_eq_prod`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### Proof obligations: the number of work items of a launch over a shape -/

/-- The product of the extents of a list of axes, as a product of a list (for `Grid.ofShape`, `Layout.grid1`). -/
theorem Lemmas.axesSize_eq_prod : ∀ l : List Nat, axesSize l = l.prod
  | [] => rfl
  | [a] => by simp [axesSize]
  | a :: b :: rest => by
    have ih := Lemmas.axesSize_eq_prod (b :: rest)
    simp only [axesSize, ih, List.prod_cons]

/-- **The launch over all the indices of a shape**: one axis per leaf of the shape. -/
def Grid.ofShape {q : Rank} (shape : Shape q) : Grid :=
  ⟨shape.numel, shape.toList, by rw [Lemmas.axesSize_eq_prod, HTuple.Lemmas.numel_eq_prod]⟩

/-- The offset of a layout in flat storage, as an integer of a kernel. -/
def Layout.offZ {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Int :=
  ((l.offset.toScalar : Nat) : Int)

/-- The strides of a layout in flat storage, one per axis, as integers of a kernel. -/
def Layout.strsZ {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : List Int :=
  l.stride.toList.map fun s => ((s.toScalar : Nat) : Int)

/-- The normalised axes of the shape for one layout (`Axes.normOf`). -/
def Layout.axes1 {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : List (Nat × List Int) :=
  Axes.normOf shape.toList [Layout.strsZ l]

/-- The extents of the normalised axes of the shape for one layout. -/
def Layout.dims1 {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : List Nat :=
  (Layout.axes1 l).map (·.1)

/-- **The integers of one layout on its normalised axes**, for `Expr.posAt` with `D = 0` and `B = 2 r`
(`Axes.layoutInts`): what a kernel that reads the entries of the layout by their row-major position takes. -/
def Layout.ints1 {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Nat → Int :=
  Axes.layoutInts (Layout.dims1 l) (Layout.offZ l) (Axes.strides (Layout.axes1 l) 0)

/-- The integers of one layout on its normalised axes for `Expr.layoutPos` with `B = 0`: the offset, then the
strides. What a store kernel that stores (or reads) at the position of its work item in the layout takes. -/
def Layout.ints0 {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Nat → Int :=
  fun j => (Layout.offZ l :: Axes.strides (Layout.axes1 l) 0).getD j 0

/-- The launch over all the indices of the shape, on the normalised axes of one layout. -/
def Layout.grid1 {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Grid :=
  ⟨shape.numel, Layout.dims1 l, by
    rw [Lemmas.axesSize_eq_prod, HTuple.Lemmas.numel_eq_prod]
    exact (Axes.Lemmas.prod_normOf shape.toList [Layout.strsZ l]).symm⟩

/-- The normalised axes of the shape for two layouts (`Axes.normOf`): axes of extent `1` dropped, chained axes
merged. Two contiguous layouts of any rank are one axis. The axes of an update (`Ops.update`) and of a dot
product (`Ops.dotByLanes`). -/
def Layout.axes2 {q : Rank} {shape : Shape q} {n m : Nat} (xl : Layout shape h(n)) (yl : Layout shape h(m)) :
    List (Nat × List Int) :=
  Axes.normOf shape.toList [Layout.strsZ xl, Layout.strsZ yl]

/-- The extents of the normalised axes of the shape for two layouts. -/
def Layout.dims2 {q : Rank} {shape : Shape q} {n m : Nat} (xl : Layout shape h(n)) (yl : Layout shape h(m)) :
    List Nat :=
  (Layout.axes2 xl yl).map (·.1)

/-- The launch over all the indices of the shape, on the normalised axes of two layouts. -/
def Layout.grid2 {q : Rank} {shape : Shape q} {n m : Nat} (xl : Layout shape h(n)) (yl : Layout shape h(m)) : Grid :=
  ⟨shape.numel, (Layout.axes2 xl yl).map (·.1), by
    rw [Lemmas.axesSize_eq_prod, HTuple.Lemmas.numel_eq_prod]
    exact (Axes.Lemmas.prod_normOf shape.toList [Layout.strsZ xl, Layout.strsZ yl]).symm⟩

/-- The integers of two layouts on their normalised axes: the layout of `x`, then the layout of `y`, each its
offset and its strides. What a store kernel that reads at the position of its work item in the first layout and
stores at its position in the second takes (`updN`, `axpySelfN`). -/
def Layout.ints2 {q : Rank} {shape : Shape q} {n m : Nat} (xl : Layout shape h(n)) (yl : Layout shape h(m)) :
    Nat → Int :=
  fun j => ((Layout.offZ xl :: Axes.strides (Layout.axes2 xl yl) 0) ++
    (Layout.offZ yl :: Axes.strides (Layout.axes2 xl yl) 1)).getD j 0

/-! ### The strides of a vector and of a matrix -/

/-- The stride of the layout of a vector, as an integer of a kernel: the entry `k` is at
`offZ + k * leafStride` (`Layout.Lemmas.pos_vec`). -/
@[inline] def Layout.leafStride {e n : Nat} (l : Layout (.leaf e) h(n)) : Int :=
  ((l.stride.toScalar.toScalar : Nat) : Int)

/-- The stride of the rows of the layout of a matrix: from an entry to the entry below it. The entry `(i, j)` is
at `offZ + i * rowStride + j * colStride` (`Layout.Lemmas.pos_mat`). -/
@[inline] def Layout.rowStride {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) : Int :=
  ((l.stride.fst.toScalar.toScalar : Nat) : Int)

/-- The stride of the columns of the layout of a matrix: from an entry to the entry on its right. -/
@[inline] def Layout.colStride {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) : Int :=
  ((l.stride.snd.toScalar.toScalar : Nat) : Int)

/-! ### The strides of a batch of matrices -/

/-- The stride of the last axis of a group of axes; `d` for a group without an axis. -/
def Layout.lastStride : {p : HTuple.Profile} → HTuple (HTuple Nat .leaf) p → Nat → Nat
  | .unit, .unit, d => d
  | .leaf, .leaf s, _ => s.toScalar
  | .prod _ _, .prod sa sb, d => Layout.lastStride sb (Layout.lastStride sa d)

/-- The walk over the strides of a group of axes from its last axis: `some` (`c` times the entries of the group)
when the stride of every axis is `c` times the entries of the axes after it (the row-major strides times `c`),
else `none`. No list is built. -/
def Layout.chainGo : {p : HTuple.Profile} → HTuple Nat p → HTuple (HTuple Nat .leaf) p → Nat → Option Nat
  | .unit, .unit, .unit, c => some c
  | .leaf, .leaf e, .leaf s, c => if s.toScalar = c then some (c * e) else none
  | .prod _ _, .prod a b, .prod sa sb, c =>
    match Layout.chainGo b sb c with
    | some c' => Layout.chainGo a sa c'
    | none => none

/-- **The stride of a group of axes read as one axis**: `some t` when the strides of the group are the row-major
ones times `t` (the stride of its last axis), so that the index `x` of the group is at `t` times its row-major
position (`Layout.Lemmas.dot_groupStride`); `none` otherwise. -/
def Layout.groupStride {p : HTuple.Profile} (sh : HTuple Nat p) (st : HTuple (HTuple Nat .leaf) p) : Option Nat :=
  match Layout.chainGo sh st (Layout.lastStride st 0) with
  | some _ => some (Layout.lastStride st 0)
  | none => none

/-- **The strides of a layout of a batch of matrices**, the shape `batch × rows × columns` (each a group of axes):
`some (sb, sx, sy)` when each group is read as one axis (`Layout.groupStride`), so that the entry `(x, y)` of the
matrix `b` is at `offset + b sb + x sx + y sy`, with `b`, `x`, `y` the row-major positions in the groups
(`Layout.Lemmas.pos_matStrides`); `none` otherwise. A walk over the strides; no list is built.

```
batch 2 of 3 x 4, flat storage of 24:   strides (12 | 4 | 1)     some (12, 4, 1)   row-major
                                        strides (12 | 1 | 3)     some (12, 1, 3)   each matrix column-major
                                        strides (0 | 4 | 1)      some (0, 4, 1)    one matrix shared by the batch
rows 2 x 3 (one group), stride (1, 2)                            none              the group is not one axis
``` -/
def Layout.matStrides {pb px py : Rank} {sb : Shape pb} {sx : Shape px} {sy : Shape py} {n : Nat}
    (l : Layout (.prod sb (.prod sx sy)) h(n)) : Option (Nat × Nat × Nat) :=
  match Layout.groupStride sb l.stride.fst, Layout.groupStride sx l.stride.snd.fst,
      Layout.groupStride sy l.stride.snd.snd with
  | some b, some x, some y => some (b, x, y)
  | _, _, _ => none

/-! ## Row-major layouts -/

/-- The row-major strides of axes with the extents `dims` that are followed by axes of `acc` entries. The
specification side of `Layout.rowGo` (`Layout.Lemmas.Internal.rowGo_spec`). -/
def Layout.rowStridesAcc : List Nat → Nat → List Int
  | [], _ => []
  | _ :: es, acc => ((es.prod * acc : Nat) : Int) :: Layout.rowStridesAcc es acc

/-- The layout has the row-major strides of the shape: with its offset it is contiguous. The specification side
of `Layout.plain` (`Layout.Lemmas.rowMajorStrides_of_rowGo`). -/
def Layout.rowMajorStrides {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Bool :=
  Layout.strsZ l == Axes.rowStrides shape.toList

/-- The walk over the strides of a layout from the last axis: `c` is `0` when a stride was not the row-major one,
else one more than the number of entries of the axes walked. No list is built. -/
def Layout.rowGo : {p : HTuple.Profile} → HTuple Nat p → HTuple (HTuple Nat .leaf) p → Nat → Nat
  | .unit, .unit, .unit, c => c
  | .leaf, .leaf e, .leaf s, c => if c ≠ 0 ∧ s.toScalar = c - 1 then (c - 1) * e + 1 else 0
  | .prod _ _, .prod a b, .prod sa sb, c => Layout.rowGo a sa (Layout.rowGo b sb c)

/-- **The layout is the row-major one from position `0`**: the entry of an index is at its row-major position
(`Layout.Lemmas.pos_plain`). A walk over the strides (it starts after no axis: one entry), and the offset.

```
shape 2 x 3, flat storage of 6:   strides (3, 1), offset 0     plain
                                  strides (1, 2), offset 0     not plain (column-major)
                                  strides (3, 1), offset 6     not plain (the second matrix of a batch)
``` -/
def Layout.plain {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Bool :=
  Layout.rowGo shape l.stride 2 != 0 && l.offset.toScalar == 0

/-- **The layout has the row-major strides of its shape** (from any offset): its entries are consecutive memory
in the order of the indices. A walk over the strides (`Layout.rowGo`); nothing is built. -/
@[inline] def Layout.isRowMajor {r : Rank} {shape : Shape r} {n : Nat} (l : Layout shape h(n)) : Bool :=
  Layout.rowGo shape l.stride 2 != 0

/-! ## The numbers of a launch, computed once

`Layout.grid1 l`, `Layout.ints0 l`, `Layout.grid2 x y`, `Layout.ints2 x y` each normalise the axes of the layouts,
and a function `Nat → Int` of integers is read once per parameter: a launch over `r` axes that takes its numbers
from them normalises the axes several times. The run-time bodies of the operations (`Ops/Internal/`, and the
compiled ones of `Host/`) normalise once and pass the numbers as a grid and a list:

* `Env.ofList l N`: the values of `N` integer parameters from a list, in one pass (`Lemmas.ofList_eq`: it is
  `Env.ints` of the entries of the list);
* `Grid.ofAxes`: the grid of a launch over axes that are already normalised;
* `Layout.ints1List`, `Axes.axesIntsList`: `Layout.ints1` and `Axes.axesInts` as lists.

For a shape of one axis of an extent other than `1` nothing is normalised: the grid and the integers are read from
the layout (`Layout.Lemmas.one_grid1`, `one_ints0`, `one_grid2`, `one_ints2`, `Run/LayoutLemmas.lean`). -/

/-- The values of `N` integer parameters from a list (`0` beyond its end): `Env.ints` of the entries of the list
(`Lemmas.ofList_eq`), in one pass. -/
@[specialize] def Env.ofList {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] :
    List Int → (N : Nat) → Env R (List.replicate N Ty.int)
  | _, 0 => ()
  | l, N + 1 => (l.headD 0, Env.ofList l.tail N)

/-- The grid of a launch over the normalised axes `ax` of a shape: `Layout.grid1`, `Layout.grid2`. -/
@[specialize] def Grid.ofAxes (numel : Nat) (ax : List (Nat × List Int)) (h : numel = axesSize (ax.map (·.1))) :
    Grid :=
  ⟨numel, ax.map (·.1), h⟩

/-- The integers of one layout on the axes `d` (`Axes.layoutInts`, `Layout.ints1`), as a list: the row-major
strides of the axes, their extents, the offset and the strides of the layout. -/
@[specialize] def Layout.ints1List (d : List Nat) (off : Int) (strs : List Int) : List Int :=
  ((List.range d.length).map fun k => ((axisStride d d.length k : Nat) : Int)) ++
    ((d.map fun e => ((e : Nat) : Int)) ++ off :: strs)

/-- The integers of the axes `d` followed by `tail` (`Axes.axesInts`), as a list. -/
def Axes.axesIntsList (d : List Nat) (tail : List Int) : List Int :=
  ((List.range d.length).map fun k => ((axisStride d d.length k : Nat) : Int)) ++
    ((d.map fun e => ((e : Nat) : Int)) ++ tail)

end NumLean.KernelLang
