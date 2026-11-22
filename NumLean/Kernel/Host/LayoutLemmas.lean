module

public import NumLean.Kernel.Host.Internal.Layout
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# Layouts that are row-major: the theorems

* `Layout.Lemmas.dot_rowStrides`, `pos_rowMajorStrides`: with the row-major strides, the position of an index is
  the offset plus its row-major position;
* `Layout.Lemmas.rowMajorStrides_of_rowGo`: a layout that passes the walk has the row-major strides;
* **`Layout.Lemmas.pos_plain`**: a plain layout sends the index at the row-major position `e` to the entry `e`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Layout.Lemmas

/-- With the row-major strides, the position of indices is their row-major position. -/
theorem dot_rowStrides : ∀ (es ds : List Nat), Axes.dot ds (Layout.rowStrides es) = (Axes.flat es ds : Int)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: es, d :: ds => by
    simp only [Layout.rowStrides, Axes.dot, Axes.flat, dot_rowStrides es ds]
    push_cast
    rfl

variable {q : Rank} {shape : Shape q}

/-- **The position of the index at the row-major position `i` in a layout with the row-major strides is
`offset + i`.** -/
theorem pos_rowMajorStrides {m : Nat} (l : Layout shape h(m)) (h : Layout.rowMajorStrides l = true) (i : Nat)
    (hi : i < shape.numel) :
    (((l.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int)
      = Layout.offZ l + (i : Int) := by
  have hi' : i < shape.toList.prod := by rw [← Axes.Lemmas.numel_eq_prod]; exact hi
  have hs : Layout.strsZ l = Layout.rowStrides shape.toList := by simpa [Layout.rowMajorStrides] using h
  rw [← Axes.Lemmas.layout_pos_fromFin, hs, Axes.Lemmas.digits_eq_dig _ _ hi', dot_rowStrides,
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

end Layout.Lemmas

end NumLean.KernelLang
