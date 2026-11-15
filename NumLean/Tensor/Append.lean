module

public import NumLean.Tensor.BasicLemmas

@[expose] public section

/-!
# Growing a tensor along its leading axis

`Tensor.push` adds one element to a vector, `Tensor.append` concatenates two vectors and
`Tensor.appendRows` concatenates two tensors indexed by `Fin m × J` and `Fin n × J` (the indices
are row-major, so this is concatenation along the leading axis). All three go through the
storage's own `HasFlatRepr.push` and `ArrayType.append`: nothing is copied beyond the growth of
the storage.

The `getElem` lemmas say that the old elements keep their indices (`Fin.castSucc`,
`Fin.castAdd`) and the new ones are at `Fin.last`, `Fin.natAdd`.
-/

namespace NumLean
namespace Tensor

variable {X : Type u} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- Add one element at the end of a vector. -/
@[inline]
def push {n : Nat} (xs : Tensor X (Fin n)) (x : X) : Tensor X (Fin (n + 1)) :=
  ⟨HasFlatRepr.push xs.data x, by
    rw [HasFlatRepr.size_push, xs.size_data, Nat.add_mul, Nat.one_mul]⟩

/-- Concatenate two vectors. -/
@[inline]
def append {m n : Nat} (xs : Tensor X (Fin m)) (ys : Tensor X (Fin n)) :
    Tensor X (Fin (m + n)) :=
  ⟨ArrayType.append xs.data ys.data, by
    rw [ArrayType.size_append, xs.size_data, ys.size_data, Nat.add_mul]⟩

/-- Concatenate two tensors along the leading axis. -/
@[inline]
def appendRows {m n nJ : Nat} {J : Type v'} [IndexType J nJ]
    (xs : Tensor X (Fin m × J)) (ys : Tensor X (Fin n × J)) :
    Tensor X (Fin (m + n) × J) :=
  ⟨ArrayType.append xs.data ys.data, by
    rw [ArrayType.size_append, xs.size_data, ys.size_data, Nat.add_mul, Nat.add_mul]⟩

variable {m n nJ : Nat} {J : Type v'} [IndexType J nJ]

@[simp]
theorem data_push (xs : Tensor X (Fin n)) (x : X) :
    (xs.push x).data = HasFlatRepr.push xs.data x := rfl

@[simp]
theorem data_append (xs : Tensor X (Fin m)) (ys : Tensor X (Fin n)) :
    (xs.append ys).data = ArrayType.append xs.data ys.data := rfl

@[simp]
theorem data_appendRows (xs : Tensor X (Fin m × J)) (ys : Tensor X (Fin n × J)) :
    (xs.appendRows ys).data = ArrayType.append xs.data ys.data := rfl

omit [HasDefaultFlatRepr X Ks] in
/-- `HasFlatRepr.get` at the offset `size xs.data + off` of an appended storage reads `ys` at
`off`. -/
private theorem get_append_offset (xs ys : Ks) (off off' : Nat)
    (h : off = ArrayType.size xs + off') (hoff : off + nX ≤ ArrayType.size (ArrayType.append xs ys))
    (hoff' : off' + nX ≤ ArrayType.size ys) :
    HasFlatRepr.get (X := X) (ArrayType.append xs ys) off hoff =
      HasFlatRepr.get (X := X) ys off' hoff' := by
  subst h
  have hs : ArrayType.size xs ≤ ArrayType.size xs + off' := Nat.le_add_right _ _
  rw [HasFlatRepr.get_append_right _ _ _ hs (by rw [ArrayType.size_append] at hoff; exact hoff)]
  simp only [Nat.add_sub_cancel_left]

theorem getElem_push_castSucc (xs : Tensor X (Fin n)) (x : X) (i : Fin n) :
    (xs.push x)[i.castSucc] = xs[i] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  exact HasFlatRepr.get_push_lt _ _ _ _

theorem getElem_push_last (xs : Tensor X (Fin n)) (x : X) :
    (xs.push x)[Fin.last n] = x := by
  rw [getElem_eq_get, get]
  simp only [offset, data_push, IndexType.toFin]
  have key : ∀ (off : Nat) (h : off = ArrayType.size xs.data) hh,
      HasFlatRepr.get (HasFlatRepr.push xs.data x) off hh = x := by
    intro off h hh; subst h; exact HasFlatRepr.get_push_eq _ _
  exact key _ (by simp [xs.size_data]) _

theorem getElem_append_castAdd (xs : Tensor X (Fin m)) (ys : Tensor X (Fin n)) (i : Fin m) :
    (xs.append ys)[i.castAdd n] = xs[i] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [offset, data_append, IndexType.toFin]
  exact HasFlatRepr.get_append_left _ _ _ _

theorem getElem_append_natAdd (xs : Tensor X (Fin m)) (ys : Tensor X (Fin n)) (j : Fin n) :
    (xs.append ys)[j.natAdd m] = ys[j] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [offset, data_append, IndexType.toFin]
  refine get_append_offset _ _ _ _ ?_ _ _
  rw [xs.size_data]
  simp [Fin.natAdd, Nat.add_mul]

theorem getElem_appendRows_castAdd (xs : Tensor X (Fin m × J)) (ys : Tensor X (Fin n × J))
    (i : Fin m) (j : J) :
    (xs.appendRows ys)[(i.castAdd n, j)] = xs[(i, j)] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [data_appendRows]
  exact HasFlatRepr.get_append_left _ _ _ (xs.offset_add_width_le_size (i, j))

theorem getElem_appendRows_natAdd (xs : Tensor X (Fin m × J)) (ys : Tensor X (Fin n × J))
    (i : Fin n) (j : J) :
    (xs.appendRows ys)[(i.natAdd m, j)] = ys[(i, j)] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [data_appendRows]
  refine get_append_offset _ _ _ _ ?_ _ _
  rw [xs.size_data]
  simp only [offset, IndexType.toFin, Fin.natAdd]
  ring

end Tensor
end NumLean
