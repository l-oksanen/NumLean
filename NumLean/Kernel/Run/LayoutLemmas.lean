module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Run.Layout

/-!
# NumLean's layouts as launches over axes: the theorems

* `Axes.Lemmas.numel_eq_prod`, `rowMajorIndex_eq_flat`, `toList_lt`, `toScalar_dot`: NumLean's shapes and indices
  (hierarchical tuples) on their leaves;
* `Axes.Lemmas.digits_rowMajorIndex`: the indices of the work item at the row-major position of an index of a
  shape are the leaves of that index;
* `Axes.Lemmas.layout_pos`: **the offset plus `Axes.dot` of the indices of that work item with the strides is the
  entry the layout sends the index to**;
* `Axes.Lemmas.layout_pos_fromFin`: the same for the work item `i`, whose index is NumLean's `fromFin i`.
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
      numel_eq_prod]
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
    (by rw [← numel_eq_prod]; exact he)
  exact h.trans (congrArg (Layout.offZ l + ·) hd)

/-- The row-major position of an index of a product of shapes. -/
theorem Lemmas.toFin_prod {p q : Rank} {s : Shape p} {t : Shape q} (x : FinHTuple s) (y : FinHTuple t) :
    (IndexType.toFin (x.prod y)).val = (IndexType.toFin y).val + t.numel * (IndexType.toFin x).val := rfl

end Axes

end NumLean.KernelLang
