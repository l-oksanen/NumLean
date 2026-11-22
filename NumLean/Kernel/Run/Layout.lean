module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# NumLean's layouts as launches over axes

A layout `Layout shape h(m)` of NumLean places the indices of `shape` (of any rank) in flat storage of `m`
entries: an offset and one stride per axis. A store kernel over the axes of `shape` takes it as integers:

* `Grid.ofShape shape`: the launch over all the indices of `shape`: its axes are the leaves of `shape`, and the
  work item `i` is the index at the row-major position `i` (NumLean's `fromFin`);
* `Layout.offZ l`, `Layout.strsZ l`, `Layout.intsZ l`: the offset and the strides of the layout, as the integers
  of a kernel (`intsZ`: the offset followed by the strides);
* `Layout.axes1 l`, `Layout.dims1 l`, `Layout.grid1 l`: the normalised axes of the shape for one layout, their
  extents, and the launch over them;
* `Layout.ints1 l`: the integers of the layout on its normalised axes for `Expr.posAt` (the row-major strides,
  the extents, the offset and the strides: `Axes.layoutInts`); `Layout.ints0 l`: the offset and the strides for
  `Expr.layoutPos` at the position of the work item.

That the position `Expr.layoutPos` computes for the work item `i` is the entry the layout sends that index to:
`Axes.Lemmas.layout_pos` (`Run/LayoutLemmas.lean`).

Proof obligations kept here: `Lemmas.axesSize_eq_prod` and `Axes.Lemmas.numel_eq_prod` (the number of work items
of `Grid.ofShape` and `Layout.grid1` is the product of their axes).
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

/-- The number of indices of a shape is the product of its leaves (for `Grid.ofShape`, `Layout.grid1`). -/
theorem Axes.Lemmas.numel_eq_prod {p : HTuple.Profile} (s : HTuple Nat p) : s.numel = s.toList.prod := by
  induction s with
  | unit => rfl
  | leaf n => simp [HTuple.numel, HTuple.toList]
  | prod l r hl hr => simp [HTuple.numel, hl, hr]

/-- **The launch over all the indices of a shape**: one axis per leaf of the shape. -/
def Grid.ofShape {q : Rank} (shape : Shape q) : Grid :=
  ⟨shape.numel, shape.toList, by rw [Lemmas.axesSize_eq_prod, Axes.Lemmas.numel_eq_prod]⟩

/-- The offset of a layout in flat storage, as an integer of a kernel. -/
def Layout.offZ {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Int :=
  ((l.offset.toScalar : Nat) : Int)

/-- The strides of a layout in flat storage, one per axis, as integers of a kernel. -/
def Layout.strsZ {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : List Int :=
  l.stride.toList.map fun s => ((s.toScalar : Nat) : Int)

/-- The integer parameters of a layout: the offset, then the strides. -/
def Layout.intsZ {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : List Int :=
  Layout.offZ l :: Layout.strsZ l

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
    rw [Lemmas.axesSize_eq_prod, Axes.Lemmas.numel_eq_prod]
    exact (Axes.Lemmas.prod_normOf shape.toList [Layout.strsZ l]).symm⟩

end NumLean.KernelLang
