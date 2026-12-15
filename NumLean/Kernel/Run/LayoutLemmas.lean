/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Run.Internal.Layout

/-!
# NumLean's layouts as launches over axes: the theorems

* `Axes.Lemmas.rowMajorIndex_eq_flat`, `toList_lt`, `toScalar_dot`: NumLean's shapes and indices (hierarchical
  tuples) on their leaves;
* `Axes.Lemmas.digits_rowMajorIndex`: the indices of the work item at the row-major position of an index of a
  shape are the leaves of that index;
* `Axes.Lemmas.layout_pos`: **the offset plus `Axes.dot` of the indices of that work item with the strides is the
  entry the layout sends the index to**;
* `Axes.Lemmas.layout_pos_fromFin`: the same for the work item `i`, whose index is NumLean's `fromFin i`;
  `Axes.Lemmas.length_strsZ`, `posZ_ints1`, `toFin_prod`;
* `Layout.Lemmas.pos_vec`, `pos_mat`: **the entry of the layout of a vector (of a matrix)**: the index `k` is at
  `offZ + k * leafStride`, the index `(i, j)` at `offZ + i * rowStride + j * colStride`;
  `Layout.Lemmas.vec_inj`, `mat_inj`: an injective layout of a vector (of a matrix) sends different indices to
  different positions of that form (the independence of the launches that store through it);
* `Layout.Lemmas.pos_rowMajorStrides`: with the row-major strides, the position of an index is the offset plus its
  row-major position; `rowMajorStrides_of_rowGo`: a layout that passes the walk has the row-major strides;
  **`Layout.Lemmas.pos_plain`**: a plain layout sends the index at the row-major position `e` to the entry `e`;
* `Layout.Lemmas.dot_groupStride`: a group of axes with the stride `t` (`Layout.groupStride`) sends its index to `t`
  times its row-major position; **`Layout.Lemmas.pos_matStrides`**: with the strides `(sb, sx, sy)` of a batch of
  matrices (`Layout.matStrides`), the entry `(x, y)` of the matrix `b` is at `offset + b sb + x sx + y sy`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Axes

/-- NumLean's row-major index is the row-major position on the leaves. -/
theorem Lemmas.rowMajorIndex_eq_flat {p : HTuple.Profile} (s x : HTuple Nat p) :
    x.rowMajorIndex s = flat s.toList x.toList := by
  induction s with
  | unit => cases x; rfl
  | leaf n => cases x; simp [HTuple.rowMajorIndex, HTuple.toList, flat]
  | prod l r hl hr =>
    cases x with | prod xl xr =>
    show xr.rowMajorIndex r + r.numel * xl.rowMajorIndex l = flat (l.toList ++ r.toList) (xl.toList ++ xr.toList)
    rw [flat_append _ _ _ _ (by rw [HTuple.Lemmas.length_toList, HTuple.Lemmas.length_toList]), hl, hr,
      HTuple.Lemmas.numel_eq_prod]
    ring

/-- An index inside a shape is inside it leaf by leaf. -/
theorem Lemmas.toList_lt {p : HTuple.Profile} (s x : HTuple Nat p) (h : x <ₑ s) :
    ∀ k (h1 : k < s.toList.length) (h2 : k < x.toList.length), x.toList[k] < s.toList[k] := by
  induction s with
  | unit => cases x; intro k h1; simp [HTuple.toList] at h1
  | leaf n =>
    cases x with | leaf i =>
    intro k h1 h2
    have hk : k = 0 := by simp [HTuple.toList] at h1; omega
    subst hk
    simpa [HTuple.toList] using h
  | prod l r hl hr =>
    cases x with | prod xl xr =>
    intro k h1 h2
    have h' : xl <ₑ l ∧ xr <ₑ r := by simpa using h
    have e1 : xl.toList.length = l.toList.length := by
      rw [HTuple.Lemmas.length_toList, HTuple.Lemmas.length_toList]
    have h1' : k < (l.toList ++ r.toList).length := h1
    have h2' : k < (xl.toList ++ xr.toList).length := h2
    show (xl.toList ++ xr.toList)[k]'h2' < (l.toList ++ r.toList)[k]'h1'
    by_cases hk : k < l.toList.length
    · rw [List.getElem_append_left hk, List.getElem_append_left (by omega)]
      exact hl xl h'.1 k hk (by omega)
    · rw [List.length_append] at h1' h2'
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [e1]
      exact hr xr h'.2 _ (by omega) (by omega)

/-- NumLean's dot product of an index with the strides of a flat layout is `Axes.dot` on the leaves. -/
theorem Lemmas.toScalar_dot {p : HTuple.Profile} (x : HTuple Nat p) (st : HTuple (HTuple Nat .leaf) p) :
    (((x.dot st : HTuple Nat .leaf).toScalar : Nat) : Int)
      = dot x.toList (st.toList.map fun s => ((s.toScalar : Nat) : Int)) := by
  induction x with
  | unit => cases st; rfl
  | leaf n =>
    cases st with | leaf s =>
    cases s with | leaf s =>
    simp [HTuple.dot, HTuple.dotWith, HTuple.toList, dot]
  | prod l r hl hr =>
    cases st with | prod sl sr =>
    show ((((l.dot sl + r.dot sr : HTuple Nat .leaf)).toScalar : Nat) : Int) = _
    simp only [HTuple.toList, List.map_append]
    rw [dot_append _ _ _ _ (by simp [HTuple.Lemmas.length_toList]), ← hl, ← hr]
    generalize l.dot sl = a
    generalize r.dot sr = b
    cases a; cases b; rfl

/-- **The indices of the work item at the row-major position of an index of a shape are its leaves.** -/
theorem Lemmas.digits_rowMajorIndex {q : Rank} {shape : Shape q} (t : FinHTuple shape) :
    digits shape.toList (t.val.rowMajorIndex shape) = t.val.toList := by
  rw [rowMajorIndex_eq_flat]
  exact digits_flat _ _ (by rw [HTuple.Lemmas.length_toList, HTuple.Lemmas.length_toList])
    (toList_lt shape t.val t.isLt)

/-- **The position a kernel computes is the entry of the layout**: the offset plus `Axes.dot` of the indices of
the work item at the row-major position of `t` with the strides is the entry the layout sends `t` to. -/
theorem Lemmas.layout_pos {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) (t : FinHTuple shape) :
    Layout.offZ l + dot (digits shape.toList (t.val.rowMajorIndex shape)) (Layout.strsZ l)
      = (((l.eval t.val).toScalar : Nat) : Int) := by
  rw [digits_rowMajorIndex, Layout.strsZ, ← toScalar_dot]
  show _ = ((((l.offset + t.val.dot l.stride : HTuple Nat .leaf)).toScalar : Nat) : Int)
  unfold Layout.offZ
  generalize l.offset = a
  generalize t.val.dot l.stride = b
  cases a; cases b; rfl

/-- The position a kernel computes for the work item `i` of the launch over a shape: the entry the layout sends
the index `fromFin i` to. -/
theorem Lemmas.layout_pos_fromFin {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) (i : Nat)
    (hi : i < shape.numel) :
    Layout.offZ l + dot (digits shape.toList i) (Layout.strsZ l)
      = (((l.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← layout_pos, FinHTuple.Lemmas.rowMajorIndex_fromFin]

/-- A layout has one stride per leaf of the shape. -/
theorem Lemmas.length_strsZ {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) :
    (Layout.strsZ l).length = shape.toList.length := by
  rw [Layout.strsZ, List.length_map, HTuple.Lemmas.length_toList, HTuple.Lemmas.length_toList]

/-- **The position `Expr.posAt` computes with the integers of a layout** (`Layout.ints1`) for the row-major
position `e`: the entry the layout sends the index `fromFin e` to. -/
theorem Lemmas.posZ_ints1 {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) (e : Nat)
    (he : e < shape.numel) :
    posZ (Layout.ints1 l) (Layout.dims1 l).length 0 (2 * (Layout.dims1 l).length) (e : Int)
      = (((l.eval (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).val).toScalar : Nat) : Int) := by
  rw [← layout_pos_fromFin]
  have h := posZ_layoutInts (Layout.dims1 l) (Layout.offZ l) (strides (Layout.axes1 l) 0)
    (by simp [strides, Layout.dims1]) e
  have hd := dot_normOf shape.toList [Layout.strsZ l] 0 (by simp) (length_strsZ l) e
    (by rw [← HTuple.Lemmas.numel_eq_prod]; exact he)
  exact h.trans (congrArg (Layout.offZ l + ·) hd)

/-- The row-major position of an index of a product of shapes. -/
theorem Lemmas.toFin_prod {p q : Rank} {s : Shape p} {t : Shape q} (x : FinHTuple s) (y : FinHTuple t) :
    (IndexType.toFin (x.prod y)).val = (IndexType.toFin y).val + t.numel * (IndexType.toFin x).val := rfl

end Axes

namespace Layout.Lemmas

variable {q : Rank} {shape : Shape q}

/-! ### A vector and a matrix -/

/-- **The entry of the layout of a vector**: the index `k` is at `offset + k * leafStride`. -/
theorem pos_vec {K m : Nat} (l : Layout (.leaf K) h(m)) (k : Nat) :
    (((l.eval (.leaf k)).toScalar : Nat) : Int) = Layout.offZ l + (k : Int) * Layout.leafStride l := by
  obtain ⟨⟨off, str⟩, hb⟩ := l
  cases off with | leaf o =>
  cases str with | leaf s =>
  cases s with | leaf s =>
  show ((o + k * s : Nat) : Int) = (o : Int) + (k : Int) * (s : Int)
  push_cast
  rfl

/-- **The entry of the layout of a matrix**: the index `(i, j)` is at `offset + i * rowStride + j * colStride`. -/
theorem pos_mat {I J m : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(m)) (i j : Nat) :
    (((l.eval (.prod (.leaf i) (.leaf j))).toScalar : Nat) : Int)
      = Layout.offZ l + (i : Int) * Layout.rowStride l + (j : Int) * Layout.colStride l := by
  obtain ⟨⟨off, str⟩, hb⟩ := l
  cases off with | leaf o =>
  cases str with | prod sr sc =>
  cases sr with | leaf sr =>
  cases sc with | leaf sc =>
  cases sr with | leaf sr =>
  cases sc with | leaf sc =>
  show ((o + (i * sr + j * sc) : Nat) : Int) = (o : Int) + (i : Int) * (sr : Int) + (j : Int) * (sc : Int)
  push_cast
  ring

/-- **An injective layout of a vector sends different entries to different positions**: the positions
`offset + g * leafStride` of the entries below the length are different. -/
theorem vec_inj {I m : Nat} (l : Layout (.leaf I) h(m)) (h : l.Injective) :
    ∀ g g' : Nat, g < I → g' < I →
      Layout.offZ l + (g : Int) * Layout.leafStride l = Layout.offZ l + (g' : Int) * Layout.leafStride l →
        g = g' := by
  intro g g' hg hg' he
  rw [← pos_vec, ← pos_vec] at he
  have key : l.evalFin (⟨.leaf g, hg⟩ : FinHTuple (.leaf I)) = l.evalFin ⟨.leaf g', hg'⟩ := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  have := congrArg FinHTuple.val (h key)
  injection this

/-- **An injective layout of a matrix sends different pairs of a row and a column to different positions**
`offset + i * rowStride + j * colStride`. -/
theorem mat_inj {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (hl : l.Injective) :
    ∀ i j i' j' : Nat, i < I → j < J → i' < I → j' < J →
      Layout.offZ l + (i : Int) * Layout.rowStride l + (j : Int) * Layout.colStride l
        = Layout.offZ l + (i' : Int) * Layout.rowStride l + (j' : Int) * Layout.colStride l → i = i' ∧ j = j' := by
  intro i j i' j' hi hj hi' hj' he
  rw [← pos_mat, ← pos_mat] at he
  have key : l.evalFin (⟨.prod (.leaf i) (.leaf j), ⟨hi, hj⟩⟩ : FinHTuple (.prod (.leaf I) (.leaf J)))
      = l.evalFin ⟨.prod (.leaf i') (.leaf j'), ⟨hi', hj'⟩⟩ := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  have h2 := congrArg FinHTuple.val (hl key)
  simp only [HTuple.prod.injEq, HTuple.leaf.injEq] at h2
  exact h2

/-! ### A batch of matrices -/

/-- **A group of axes read as one axis**: with the stride `t` of the group (`Layout.groupStride`), an index of the
group is at `t` times its row-major position. -/
theorem dot_groupStride {p : HTuple.Profile} (sh : HTuple Nat p) (st : HTuple (HTuple Nat .leaf) p) (t : Nat)
    (h : Layout.groupStride sh st = some t) (x : HTuple Nat p) :
    (x.dot st : HTuple Nat .leaf).toScalar = t * x.rowMajorIndex sh := by
  unfold Layout.groupStride at h
  split at h
  · rename_i c hc
    simp only [Option.some.injEq] at h
    rw [← h]
    exact (Internal.chainGo_spec sh st _ c hc).2 x
  · exact absurd h (by simp)

/-- **The entry of a layout of a batch of matrices**: with the strides `(sb, sx, sy)` of `Layout.matStrides`, the
index `(b, x, y)` is at `offset + b sb + x sx + y sy`, `b`, `x`, `y` the row-major positions of the three parts of
the index in their groups. -/
theorem pos_matStrides {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py} {n : Nat}
    (l : Layout (.prod gb (.prod gx gy)) h(n)) (sb sx sy : Nat) (h : Layout.matStrides l = some (sb, sx, sy))
    (xb : HTuple Nat pb) (xx : HTuple Nat px) (xy : HTuple Nat py) :
    (((l.eval (.prod xb (.prod xx xy))).toScalar : Nat) : Int)
      = Layout.offZ l + ((xb.rowMajorIndex gb * sb : Nat) : Int) + ((xx.rowMajorIndex gx * sx : Nat) : Int)
        + ((xy.rowMajorIndex gy * sy : Nat) : Int) := by
  unfold Layout.matStrides at h
  split at h
  · rename_i b x y hb hx hy
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨⟨off, str⟩, hl⟩ := l
    cases str with | prod tb trest =>
    cases trest with | prod tx ty =>
    have eb := dot_groupStride gb tb b hb xb
    have ex := dot_groupStride gx tx x hx xx
    have ey := dot_groupStride gy ty y hy xy
    show ((((off + (xb.dot tb + (xx.dot tx + xy.dot ty)) : HTuple Nat .leaf)).toScalar : Nat) : Int) = _
    unfold Layout.offZ
    show _ = (((off.toScalar : Nat) : Int)) + _ + _ + _
    generalize xb.dot tb = u at eb
    generalize xx.dot tx = v at ex
    generalize xy.dot ty = w at ey
    cases off; cases u; cases v; cases w
    simp only [HTuple.toScalar] at eb ex ey ⊢
    show (((_ + (_ + (_ + _)) : Nat)) : Int) = _
    rw [eb, ex, ey]
    push_cast
    ring
  · exact absurd h (by simp)

/-! ### Row-major layouts -/

/-- **The position of the index at the row-major position `i` in a layout with the row-major strides is
`offset + i`.** -/
theorem pos_rowMajorStrides {m : Nat} (l : Layout shape h(m)) (h : Layout.rowMajorStrides l = true) (i : Nat)
    (hi : i < shape.numel) :
    (((l.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int)
      = Layout.offZ l + (i : Int) := by
  have hi' : i < shape.toList.prod := by rw [← HTuple.Lemmas.numel_eq_prod]; exact hi
  have hs : Layout.strsZ l = Axes.rowStrides shape.toList := by simpa [Layout.rowMajorStrides] using h
  rw [← Axes.Lemmas.layout_pos_fromFin, hs, Axes.Lemmas.digits_eq_dig _ _ hi', Axes.Lemmas.dot_rowStrides,
    Axes.Lemmas.flat_dig _ _ hi']

/-- A layout that passes the walk has the row-major strides. -/
theorem rowMajorStrides_of_rowGo {m : Nat} (l : Layout shape h(m)) (h : Layout.rowGo shape l.stride 2 ≠ 0) :
    Layout.rowMajorStrides l = true := by
  obtain ⟨_, h2, _⟩ := Internal.rowGo_spec shape l.stride 2 h
  simp only [Layout.rowMajorStrides, beq_iff_eq, Layout.strsZ]
  rw [h2]
  exact Internal.rowStridesAcc_one _

/-- **A plain layout sends the index at the row-major position `e` to the entry `e`.** -/
theorem pos_plain {n : Nat} (l : Layout shape h(n)) (h : Layout.plain l = true) (e : Fin shape.numel) :
    (l.eval (IndexType.fromFin (I := FinHTuple shape) e).val).toScalar = e.val := by
  simp only [Layout.plain, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  have := pos_rowMajorStrides l (rowMajorStrides_of_rowGo l h.1) e.val e.isLt
  have h0 : Layout.offZ l = 0 := by simp [Layout.offZ, h.2]
  rw [h0, Int.zero_add] at this
  exact_mod_cast this

/-! ### The numbers of a launch, computed once -/

/-- The list of the integers of a layout on its normalised axes has the entries `Layout.ints1`. -/
theorem ints1List_ints1 {q : Rank} {shape : Shape q} {n : Nat} (l : Layout shape h(n)) :
    (fun j => (Layout.ints1List ((Layout.axes1 l).map (·.1)) (Layout.offZ l)
      (Axes.strides (Layout.axes1 l) 0)).getD j 0) = Layout.ints1 l := rfl

/-- The normalised axes of two layouts of one axis of an extent other than `1`. -/
theorem one_axes2 {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    Layout.axes2 xmap ymap = [(e, [Layout.leafStride xmap, Layout.leafStride ymap])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := xmap
  obtain ⟨⟨oy, sy⟩, hy⟩ := ymap
  cases sx with | leaf sx =>
  cases sy with | leaf sy =>
  simp [Layout.axes2, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, Layout.leafStride]

/-- The normalised axes of a layout of one axis of an extent other than `1`. -/
theorem one_axes1 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    Layout.axes1 l = [(e, [Layout.leafStride l])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := l
  cases sx with | leaf sx =>
  simp [Layout.axes1, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, Layout.leafStride]

/-- The grid of two layouts of one axis. -/
theorem one_grid2 {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (⟨e, [e], rfl⟩ : Grid) = Layout.grid2 xmap ymap := by
  simp [Layout.grid2, one_axes2 xmap ymap he, HTuple.numel]

/-- The integers of two layouts of one axis. -/
theorem one_ints2 {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (fun j => [Layout.offZ xmap, Layout.leafStride xmap, Layout.offZ ymap, Layout.leafStride ymap].getD j 0)
      = Layout.ints2 xmap ymap := by
  unfold Layout.ints2
  rw [one_axes2 xmap ymap he]
  rfl

/-- The grid of a layout of one axis. -/
theorem one_grid1 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    (⟨e, [e], rfl⟩ : Grid) = Layout.grid1 l := by
  simp [Layout.grid1, Layout.dims1, one_axes1 l he, HTuple.numel]

/-- The integers of a layout of one axis, for a kernel that stores at the position of its work item. -/
theorem one_ints0 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    (fun j => [Layout.offZ l, Layout.leafStride l].getD j 0) = Layout.ints0 l := by
  unfold Layout.ints0
  rw [one_axes1 l he]
  rfl

/-- Two layouts of one index have no normalised axis. -/
theorem unit_axes2 {n m : Nat} (xmap : Layout (.leaf 1) h(n)) (ymap : Layout (.leaf 1) h(m)) :
    Layout.axes2 xmap ymap = [] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := xmap
  obtain ⟨⟨oy, sy⟩, hy⟩ := ymap
  cases sx with | leaf sx =>
  cases sy with | leaf sy =>
  simp [Layout.axes2, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm]

/-- A layout of one index has no normalised axis. -/
theorem unit_axes1 {n : Nat} (l : Layout (.leaf 1) h(n)) : Layout.axes1 l = [] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := l
  cases sx with | leaf sx =>
  simp [Layout.axes1, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm]

/-- The grid of two layouts of one index. -/
theorem unit_grid2 {n m : Nat} (xmap : Layout (.leaf 1) h(n)) (ymap : Layout (.leaf 1) h(m)) :
    (⟨1, [], rfl⟩ : Grid) = Layout.grid2 xmap ymap := by
  simp [Layout.grid2, unit_axes2 xmap ymap, HTuple.numel]

/-- The integers of two layouts of one index: the two offsets. -/
theorem unit_ints2 {n m : Nat} (xmap : Layout (.leaf 1) h(n)) (ymap : Layout (.leaf 1) h(m)) :
    (fun j => [Layout.offZ xmap, Layout.offZ ymap].getD j 0) = Layout.ints2 xmap ymap := by
  unfold Layout.ints2
  rw [unit_axes2 xmap ymap]
  rfl

/-- The grid of a layout of one index. -/
theorem unit_grid1 {n : Nat} (l : Layout (.leaf 1) h(n)) : (⟨1, [], rfl⟩ : Grid) = Layout.grid1 l := by
  simp [Layout.grid1, Layout.dims1, unit_axes1 l, HTuple.numel]

/-- The integers of a layout of one index: the offset. -/
theorem unit_ints0 {n : Nat} (l : Layout (.leaf 1) h(n)) :
    (fun j => [Layout.offZ l].getD j 0) = Layout.ints0 l := by
  unfold Layout.ints0
  rw [unit_axes1 l]
  rfl

end Layout.Lemmas

/-- The parameters from a list are the parameters from its entries: the theorems about the kernels are stated
with `Env.ints`. -/
theorem Lemmas.ofList_eq {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] :
    ∀ (N : Nat) (l : List Int), (Env.ofList l N : Env R _) = Env.ints (fun j => l.getD j 0) N
  | 0, _ => rfl
  | N + 1, l => by
    show (l.headD 0, Env.ofList l.tail N) = (l.getD 0 0, Env.ints (fun j => l.getD (j + 1) 0) N)
    rw [Lemmas.ofList_eq N l.tail]
    cases l <;> simp

end NumLean.KernelLang
