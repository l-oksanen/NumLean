module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.Update.LayoutLemmas
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# Updates through two of NumLean's layouts of any rank: `tensorAxpy`, `tensorAxpySelf`

* `update op c xs xmap ys ymap hymap`: **`ys[ymap t] := op.eval c ys[ymap t] xs[xmap t]`** through two layouts
  `Layout shape h(n)` of **any shape**, in place: one launch of the store kernel `updN op`
  (`Lib/Update/Layout.lean`) over the **normalised** axes of the shape (`Axes.normOf`: axes of extent 1 dropped,
  chained axes merged; two contiguous layouts of any rank run the kernel of one axis). Every update of a
  destination layout from an operand is this launch: `axpy`, `mul` (`Ops/Update.lean`), `copySliceR`
  (`Ops/Copy.lean`), and with the row-major layout of the operand `scatterOp` and the scatters of a product
  (`Ops/Scatter.lean`);
* `axpy a xs xmap ys ymap hymap` (`tensorAxpy`): `y := a x + y`, the update `.axpy`;
* `axpySelf a data srcMap dstMap hd h` (`tensorAxpySelf`): `data[dst t] := a * data[src t] + data[dst t]`, fused,
  for two layouts into the one tensor `data`: one launch of `axpySelfN` in place over the same axes (the source in
  the place of `x`), nothing gathered. The disjointness of the two ranges is what lets the launch read the buffer it
  stores into.

## The numbers of a launch, computed once

An operation of `Ops/` names the grid of its launch and its integer parameters by functions of the layouts
(`axpyGrid xmap ymap`, `axpyInts xmap ymap : Nat → Int`), each of which normalises the axes of the layouts; read
that way, a launch over `r` axes normalises them several times per parameter. A backend that launches on a device
pays that on the host at every call. The launches take their numbers computed **once**, and the compiled host
code (`Host/Ops.lean`) takes the same helpers:

* `Env.ofList l N`: the values of `N` integer parameters from a list, in one pass (`Lemmas.ofList_eq`: it is
  `Env.ints` of the entries of the list);
* `gridD`: the grid of a launch over normalised axes; `leafStride`: the stride of a layout of one axis;
* `layoutList`, `axesList`: the integers of a layout (`Layout.ints1`), of axes followed by more integers
  (`Axes.axesInts`), as lists;
* `updateWith`: the launch of `update` on a grid and a list of integers; `update` normalises the axes once, and not
  at all for a shape of one axis of an extent other than `1` (a vector: the grid and the integers are read from
  the layouts, `Lemmas.one_axes2`, …).

The theorems are in `Ops/AxpyLemmas.lean`, proved in `Ops/Internal/Axpy.lean`: every entry of the results in
every model (`Lemmas.getElem_update`, `getElem_axpy`, `getElem_axpySelf`) and the equalities with NumLean's `tensorAxpy` and
`tensorAxpySelf` over `ℝ`.

Proof obligations kept here: `Lemmas.axpy_length_strsZ`, `axpy_length_strides`, `axpy_posX`, `axpy_posY`,
`axpy_posY_inj` (the positions the kernel computes for the work item `i` are the entries the layouts send the
index `fromFin i` to, and the independence of the launch); `KernelLang.Lemmas.ofList_eq`, `Lemmas.one_axes2`,
`one_axes1`, `one_grid2`, `one_ints2`, `one_grid1`, `one_ints0` (a shape of one axis of an extent other than `1` is
its own normalised axis), `Lemmas.layoutList_ints1`; `Lemmas.axpySelf_disj` (the launch of `axpySelf` may store
into the buffer it reads).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

/-- The normalised axes of the launch for two layouts (`Axes.normOf`): axes of extent 1 dropped, chained axes
merged. Two contiguous layouts of any rank are one axis. -/
def axpyAxes {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : List (Nat × List Int) :=
  Axes.normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap]

/-- The launch: all the indices of the shape, on the normalised axes. -/
def axpyGrid {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : Grid :=
  ⟨shape.numel, (axpyAxes xmap ymap).map (·.1), by
    rw [Lemmas.axesSize_eq_prod, Axes.Lemmas.numel_eq_prod]
    exact (Axes.Lemmas.prod_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap]).symm⟩

/-- The integer parameters of `updN` for two layouts: the layout of `x`, then the layout of `y`, each its offset
and its strides on the normalised axes. -/
def axpyInts {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : Nat → Int :=
  fun j => ((Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) ++
    (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1)).getD j 0

/-! ### Proof obligations: the launch of `axpy` is independent -/

/-- A layout has one stride per leaf of the shape. (For `Lemmas.axpy_posX`, `Lemmas.axpy_posY`.) -/
theorem Lemmas.axpy_length_strsZ {m : Nat} (l : Layout shape h(m)) : (Layout.strsZ l).length = shape.toList.length := by
  rw [Layout.strsZ, List.length_map, HTuple.Lemmas.length_toList, HTuple.Lemmas.length_toList]

/-- The normalised strides are as many as the normalised axes. (For `Lemmas.axpy_posX`, `Lemmas.axpy_posY`.) -/
theorem Lemmas.axpy_length_strides {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (l : Nat) :
    (Axes.strides (axpyAxes xmap ymap) l).length = (axpyGrid xmap ymap).dims.length := by
  simp [Axes.strides, axpyGrid]

/-- The position the kernel computes in the layout of `x`: the entry of the index `fromFin i`. -/
theorem Lemmas.axpy_posX {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (i : Nat) (hi : i < shape.numel) :
    Update.posN (axpyInts xmap ymap) (axpyGrid xmap ymap).dims.length 0 (axpyGrid xmap ymap) i
      = (((xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Update.Lemmas.posN_getD [] (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1) (Layout.offZ xmap)
    (Axes.strides (axpyAxes xmap ymap) 0) (axpyGrid xmap ymap) (Lemmas.axpy_length_strides xmap ymap 0) i
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 0 (by simp)
    (Lemmas.axpy_length_strsZ xmap) i (by rw [← Axes.Lemmas.numel_eq_prod]; exact hi)
  exact h.trans (congrArg (Layout.offZ xmap + ·) hd)

/-- The position the kernel computes in the layout of `y`: the entry of the index `fromFin i`. (For
`Lemmas.axpy_posY_inj`.) -/
theorem Lemmas.axpy_posY {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (i : Nat) (hi : i < shape.numel) :
    Update.posN (axpyInts xmap ymap) (axpyGrid xmap ymap).dims.length ((axpyGrid xmap ymap).dims.length + 1) (axpyGrid xmap ymap) i
      = (((ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Update.Lemmas.posN_getD (Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) [] (Layout.offZ ymap)
    (Axes.strides (axpyAxes xmap ymap) 1) (axpyGrid xmap ymap) (Lemmas.axpy_length_strides xmap ymap 1) i
  rw [List.append_nil] at h
  have e : (Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0).length = (axpyGrid xmap ymap).dims.length + 1 := by
    rw [List.length_cons, Lemmas.axpy_length_strides]
  rw [e] at h
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 1 (by simp)
    (Lemmas.axpy_length_strsZ ymap) i (by rw [← Axes.Lemmas.numel_eq_prod]; exact hi)
  exact h.trans (congrArg (Layout.offZ ymap + ·) hd)

/-- An injective layout sends different work items to different positions: the hypothesis of the independence of
the launch of `update` (and of `axpySelf`). -/
theorem Lemmas.axpy_posY_inj {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    ∀ i i' : Nat, i < (axpyGrid xmap ymap).n → i' < (axpyGrid xmap ymap).n →
      Update.posN (axpyInts xmap ymap) (axpyGrid xmap ymap).dims.length ((axpyGrid xmap ymap).dims.length + 1) (axpyGrid xmap ymap) i
        = Update.posN (axpyInts xmap ymap) (axpyGrid xmap ymap).dims.length ((axpyGrid xmap ymap).dims.length + 1) (axpyGrid xmap ymap) i' →
      i = i' := by
  intro i i' hi hi' he
  rw [Lemmas.axpy_posY xmap ymap i hi, Lemmas.axpy_posY xmap ymap i' hi'] at he
  have key : ymap.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩)
      = ymap.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩) := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  have := congrArg (fun t : FinHTuple shape => (IndexType.toFin t).val) (hymap key)
  simpa using this

end NumLean.KernelLang.Ops

/-! ## The numbers of a launch, computed once -/

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The values of `N` integer parameters from a list (`0` beyond its end): `Env.ints` of the entries of the list
(`Lemmas.ofList_eq`), in one pass. -/
@[specialize] def Env.ofList : List Int → (N : Nat) → Env R (List.replicate N Ty.int)
  | _, 0 => ()
  | l, N + 1 => (l.headD 0, Env.ofList l.tail N)

/-- The parameters from a list are the parameters from its entries. (Proof obligation of the launches on a
list of integers: the theorems about the kernels are stated with `Env.ints`.) -/
theorem Lemmas.ofList_eq : ∀ (N : Nat) (l : List Int), (Env.ofList l N : Env R _) = Env.ints (fun j => l.getD j 0) N
  | 0, _ => rfl
  | N + 1, l => by
    show (l.headD 0, Env.ofList l.tail N) = (l.getD 0 0, Env.ints (fun j => l.getD (j + 1) 0) N)
    rw [Lemmas.ofList_eq N l.tail]
    cases l <;> simp

namespace Ops

variable {q : Rank} {shape : Shape q}

/-- The grid of a launch over the normalised axes `ax` of a shape: `axpyGrid`, `Layout.grid1`. -/
@[specialize] def gridD (numel : Nat) (ax : List (Nat × List Int)) (h : numel = axesSize (ax.map (·.1))) : Grid :=
  ⟨numel, ax.map (·.1), h⟩

/-- The stride of a layout of one axis, as an integer of a kernel. -/
@[inline] def leafStride {e n : Nat} (l : Layout (.leaf e) h(n)) : Int :=
  ((l.stride.toScalar.toScalar : Nat) : Int)

/-- The integers of one layout on the axes `d` (`Axes.layoutInts`, `Layout.ints1`), as a list: the row-major
strides of the axes, their extents, the offset and the strides of the layout. -/
@[specialize] def layoutList (d : List Nat) (off : Int) (strs : List Int) : List Int :=
  ((List.range d.length).map fun k => ((axisStride d d.length k : Nat) : Int)) ++
    ((d.map fun e => ((e : Nat) : Int)) ++ off :: strs)

/-- The integers of the axes `d` followed by `tail` (`Axes.axesInts`), as a list. -/
def axesList (d : List Nat) (tail : List Int) : List Int :=
  ((List.range d.length).map fun k => ((axisStride d d.length k : Nat) : Int)) ++
    ((d.map fun e => ((e : Nat) : Int)) ++ tail)

/-- The list of the integers of a layout on its normalised axes has the entries `Layout.ints1`. (Proof obligation
of the launches that read a layout by row-major positions.) -/
theorem Lemmas.layoutList_ints1 {n : Nat} (l : Layout shape h(n)) :
    (fun j => (layoutList ((Layout.axes1 l).map (·.1)) (Layout.offZ l) (Axes.strides (Layout.axes1 l) 0)).getD j 0)
      = Layout.ints1 l := rfl

/-! ### Proof obligations: one axis has nothing to normalise -/

/-- The normalised axes of two layouts of one axis of an extent other than `1`. -/
theorem Lemmas.one_axes2 {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    axpyAxes xmap ymap = [(e, [leafStride xmap, leafStride ymap])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := xmap
  obtain ⟨⟨oy, sy⟩, hy⟩ := ymap
  cases sx with | leaf sx =>
  cases sy with | leaf sy =>
  simp [axpyAxes, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, leafStride]

/-- The normalised axes of a layout of one axis of an extent other than `1`. -/
theorem Lemmas.one_axes1 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    Layout.axes1 l = [(e, [leafStride l])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := l
  cases sx with | leaf sx =>
  simp [Layout.axes1, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, leafStride]

/-- The grid of two layouts of one axis. -/
theorem Lemmas.one_grid2 {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (⟨e, [e], rfl⟩ : Grid) = axpyGrid xmap ymap := by
  simp [axpyGrid, Lemmas.one_axes2 xmap ymap he, HTuple.numel]

/-- The integers of two layouts of one axis. -/
theorem Lemmas.one_ints2 {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (fun j => [Layout.offZ xmap, leafStride xmap, Layout.offZ ymap, leafStride ymap].getD j 0) = axpyInts xmap ymap := by
  unfold axpyInts
  rw [Lemmas.one_axes2 xmap ymap he]
  rfl

/-- The grid of a layout of one axis. -/
theorem Lemmas.one_grid1 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    (⟨e, [e], rfl⟩ : Grid) = Layout.grid1 l := by
  simp [Layout.grid1, Layout.dims1, Lemmas.one_axes1 l he, HTuple.numel]

/-- The integers of a layout of one axis, for a kernel that stores at the position of its work item. -/
theorem Lemmas.one_ints0 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    (fun j => [Layout.offZ l, leafStride l].getD j 0) = Layout.ints0 l := by
  unfold Layout.ints0
  rw [Lemmas.one_axes1 l he]
  rfl

variable {Rs : Type} [ROps R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-! ## `update`: one launch of `updN` through two layouts -/

/-- The launch of `updN op` on the grid `g` and the integers `l` of the two layouts (those of `axpyGrid`,
`axpyInts`). -/
def updateWith {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) : R^[m] :=
  (updN op g.dims.length).runInPlaceWith (updN.built op g.dims.length) rfl (c, Env.ofList l _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_independent op _ c _ _ _ _ m (Lemmas.axpy_posY_inj xmap ymap hymap))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_inPlace op _ c _ _ _ _ m)

/-- **`ys[ymap t] := op.eval c ys[ymap t] xs[xmap t]` through two layouts of any shape**, in place: one launch of
`updN op` over the normalised axes of the shape; the axes are normalised once, and not at all for a shape of one
axis. A row-major operand is the layout `Layout.rowMajor shape` (`scatterOp`, `Ops/Update.lean`). -/
def update {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hymap with
  | _, .leaf e, xmap, ymap, hymap =>
    if he : e = 1 then
      updateWith op c xs xmap ys ymap hymap (axpyGrid xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1)) rfl
    else
      updateWith op c xs xmap ys ymap hymap ⟨e, [e], rfl⟩ (Lemmas.one_grid2 xmap ymap he)
        [Layout.offZ xmap, leafStride xmap, Layout.offZ ymap, leafStride ymap] (Lemmas.one_ints2 xmap ymap he)
  | _, shape, xmap, ymap, hymap =>
    let ax := axpyAxes xmap ymap
    updateWith op c xs xmap ys ymap hymap (gridD shape.numel ax (axpyGrid xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-! ## `axpy` -/

/-- **`y := a x + y` through two layouts of any shape**, in place: what NumLean's `tensorAxpy` takes. One launch
of `updN .axpy` over the normalised axes of the shape (`update`). -/
def axpy {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : R^[m] :=
  update .axpy a xs xmap ys ymap hymap

/-! ## `axpySelf` -/

/-! ### Proof obligations: the launch of `axpySelf` may store into the buffer it reads -/

/-- Disjoint layouts: no position of a work item in the source layout is a position of a work item in the
destination layout. (The hypothesis of `Update.Lemmas.axpySelfN_inPlace`, for `axpySelf`.) -/
theorem Lemmas.axpySelf_disj {n : Nat} (srcMap dstMap : Layout shape h(n))
    (h : Disjoint srcMap.range dstMap.range) :
    ∀ i i' : Nat, i < (axpyGrid srcMap dstMap).n → i' < (axpyGrid srcMap dstMap).n →
      Update.posN (axpyInts srcMap dstMap) (axpyGrid srcMap dstMap).dims.length 0 (axpyGrid srcMap dstMap) i
        ≠ Update.posN (axpyInts srcMap dstMap) (axpyGrid srcMap dstMap).dims.length
            ((axpyGrid srcMap dstMap).dims.length + 1) (axpyGrid srcMap dstMap) i' := by
  intro i i' hi hi' he
  rw [Lemmas.axpy_posX srcMap dstMap i hi, Lemmas.axpy_posY srcMap dstMap i' hi'] at he
  have key : srcMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val
      = dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩).val := by
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  exact Set.disjoint_left.mp h ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩, rfl⟩
    ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩, key.symm⟩

/-- **`data[dst t] := a * data[src t] + data[dst t]` through two disjoint layouts of any shape**, in place: what
NumLean's `tensorAxpySelf` takes. One launch over the normalised axes of the shape; nothing is gathered. -/
def axpySelf {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) : R^[n] :=
  (axpySelfN (axpyGrid srcMap dstMap).dims.length).runInPlaceWith (axpySelfN.built _) rfl
    (a, Env.ints (axpyInts srcMap dstMap) _) (AnyBuf.ofTensor data, ()) (axpyGrid srcMap dstMap) .here
    (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Lemmas.axpy_posY_inj srcMap dstMap hd))
    (Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Lemmas.axpySelf_disj srcMap dstMap h))

end Ops

end NumLean.KernelLang
