module

public import NumLean.Sparse.CooTensor

/-!
# `CooTensor`: lemmas
-/

@[expose] public section

namespace NumLean

universe u v

namespace CooTensor

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

theorem mk?_eq_some {k : Nat} (indices : IndexArray k) (values : Tensor X (Fin k))
    (hb : indices.Bounded nI) : mk? (I := I) indices values = some ⟨k, indices, hb, values⟩ := by
  simp only [mk?, dite_eq_left hb]

theorem mk?_eq_none {k : Nat} (indices : IndexArray k) (values : Tensor X (Fin k))
    (h : ¬ indices.Bounded nI) : mk? (I := I) indices values = none := by
  simp only [mk?, dite_eq_right h]

@[simp] theorem nnz_empty : (empty : CooTensor X I).nnz = 0 := rfl

@[simp] theorem nnz_push (x : CooTensor X I) (i : I) (v : X) : (x.push i v).nnz = x.nnz + 1 := rfl

@[simp] theorem nnz_append (x y : CooTensor X I) : (x.append y).nnz = x.nnz + y.nnz := rfl

@[simp] theorem nnz_ofFn {n : Nat} (f : Fin n → I × X) : (ofFn f).nnz = n := rfl

/-! ### The entries of `push`, `append` and `ofFn`

The index type of `values` is `Fin (x.push i v).nnz`, which is `Fin (x.nnz + 1)` by `rfl` but not
syntactically, so the index is cast (`Fin.cast`, the identity on the number) to keep the instance of
`Tensor` and `IndexArray` in the statement. -/

theorem getElem_indices_push_castSucc (x : CooTensor X I) (i : I) (v : X) (k : Fin x.nnz) :
    (x.push i v).indices[Fin.cast (nnz_push x i v).symm k.castSucc] = x.indices[k] :=
  IndexArray.Lemmas.getElem_push_castSucc ..

theorem getElem_indices_push_last (x : CooTensor X I) (i : I) (v : X) :
    (x.push i v).indices[Fin.cast (nnz_push x i v).symm (Fin.last x.nnz)] = (toFin i).1 :=
  IndexArray.Lemmas.getElem_push_last ..

theorem getElem_values_push_castSucc (x : CooTensor X I) (i : I) (v : X) (k : Fin x.nnz) :
    (x.push i v).values[Fin.cast (nnz_push x i v).symm k.castSucc] = x.values[k] :=
  Tensor.Lemmas.getElem_push_castSucc ..

theorem getElem_values_push_last (x : CooTensor X I) (i : I) (v : X) :
    (x.push i v).values[Fin.cast (nnz_push x i v).symm (Fin.last x.nnz)] = v :=
  Tensor.Lemmas.getElem_push_last ..

theorem getElem_indices_append_castAdd (x y : CooTensor X I) (k : Fin x.nnz) :
    (x.append y).indices[Fin.cast (nnz_append x y).symm (k.castAdd y.nnz)] = x.indices[k] :=
  IndexArray.Lemmas.getElem_append_castAdd ..

theorem getElem_indices_append_natAdd (x y : CooTensor X I) (k : Fin y.nnz) :
    (x.append y).indices[Fin.cast (nnz_append x y).symm (k.natAdd x.nnz)] = y.indices[k] :=
  IndexArray.Lemmas.getElem_append_natAdd ..

theorem getElem_values_append_castAdd (x y : CooTensor X I) (k : Fin x.nnz) :
    (x.append y).values[Fin.cast (nnz_append x y).symm (k.castAdd y.nnz)] = x.values[k] :=
  Tensor.Lemmas.getElem_append_castAdd ..

theorem getElem_values_append_natAdd (x y : CooTensor X I) (k : Fin y.nnz) :
    (x.append y).values[Fin.cast (nnz_append x y).symm (k.natAdd x.nnz)] = y.values[k] :=
  Tensor.Lemmas.getElem_append_natAdd ..

theorem getElem_indices_ofFn {n : Nat} (f : Fin n → I × X) (k : Fin n) :
    (ofFn f).indices[Fin.cast (nnz_ofFn f).symm k] = (toFin (f k).1).1 :=
  IndexArray.Lemmas.getElem_ofFn ..

theorem getElem_values_ofFn {n : Nat} (f : Fin n → I × X) (k : Fin n) :
    (ofFn f).values[Fin.cast (nnz_ofFn f).symm k] = (f k).2 :=
  Tensor.Lemmas.getElem_ofFn ..

section Sum

variable [AddCommMonoid X]

/-- At a commutative monoid the entry of the dense tensor is the sum of the values stored at that index. -/
theorem getElem_toDense_eq_sum (x : CooTensor X I) (i : I) :
    (toDense x)[i] = ∑ k : Fin x.nnz with x.indices[k] = (toFin i).1, x.values[k] := by
  rw [getElem_toDense, Finset.sum_filter, ← Fin.foldl_add_eq_sum]
  congr 1
  funext acc k
  split_ifs <;> simp

end Sum

end CooTensor

end NumLean
