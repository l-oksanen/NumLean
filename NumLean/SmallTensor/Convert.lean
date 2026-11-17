module

public import NumLean.SmallTensor.Internal.HasFlatRepr
public import NumLean.SmallTensor.GetElemLemmas
public import NumLean.Tensor.HasFlatRepr
public import NumLean.Index.Shape
public import NumLean.Index.ShapeLemmas
public import NumLean.Index.Instances.TensorIndexType

/-!
# Conversions between `R^[…]` and `SmallTensor R s`

A tensor `Tensor R J` indexed by a tensor index type `J` of shape `s` (`TensorIndexType J nJ r s`:
`Fin n` for `h(n)`, `Fin m × Fin n` for `h(m, n)`, `Unit`, products, and `FinHTuple s` itself) and
the small tensor `SmallTensor R s` hold the same components. `J` is implicit and comes from the
expected type or from the argument: `(x.toTensor : Float64^[3, 3])`, `SmallTensor.ofTensor (t : Float64^[3])`.

Element-wise: `SmallTensor.toTensor` and `SmallTensor.ofTensor` rebuild the value from its components
(`Tensor.ofFn` of `get` at `toFinHTuple`, `SmallTensor.ofFn` of `getElem` at `fromFinHTuple`). They are
mutually inverse (`ofTensor_toTensor`, `toTensor_ofTensor`), generically in the scalar. At `ℝ`
neither is the identity: the small tensor is the function model and the tensor is a packed array.

Zero-copy: a tensor of tensors `(R^[s])^[n] = Tensor (Tensor R J) I` and a tensor of small tensors
`(SmallTensor R s)^[n] = Tensor (SmallTensor R s) I` are both one flat storage of `nI * numel s` scalars
(`nJ = numel s`, `card_eq_numel`), so `SmallTensor.ofTensors` and `SmallTensor.toTensors` only change
the type: the result shares `.data` (`data_ofTensors`, `rfl`). The size proof is the only work.
`Tests/SmallTensor/Convert.lean` checks the sharing with `ptrAddrUnsafe`.

The elements agree: `(ofTensors t)[i] = ofTensor t[i]` and `(toTensors t)[i] = toTensor t[i]`
(`getElem_ofTensors`, `getElem_toTensors`), for every scalar, floats included. They need the flat
position of `J` to be the row-major offset of its tensor index (`TensorIndexType.RowMajor`, which
every index type of `NumLean/Index/Instances/TensorIndexType.lean` has), because the small tensors are
stored row-major (`SmallTensor.getComp_eq_getElem`) and a tensor of tensors stores `t[i][j]` at
`toFin i * nJ + toFin j`.

A fallback element read from a packed tensor, `(ofTensors t)[i]`, copies `numel s` scalars
(`HasFlatRepr.get` returns an owning value); the whole-buffer conversion does not.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}
  {Ks : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks]
  {J : Type} {nJ : Nat} [IndexType J nJ] [TensorIndexType J nJ r s]
variable {m n : Nat}

/-! ### The flat index and the index type -/

/-- `flatIndex` is the flat position `IndexType.toFin` of the index type `FinHTuple s`. -/
theorem flatIndex_eq_toFin (i : FinHTuple s) : flatIndex i = IndexType.toFin i :=
  Fin.ext (flatIndex_val i)

/-- `unflatten` is `IndexType.fromFin` of the index type `FinHTuple s`. -/
theorem unflatten_eq_fromFin (k : Fin s.numel) :
    unflatten k = IndexType.fromFin (I := FinHTuple s) k := by
  have h := IndexType.fromFin_toFin (I := FinHTuple s) (unflatten k)
  rw [← flatIndex_eq_toFin, flatIndex_unflatten] at h
  exact h.symm

/-! ### Element-wise -/

/-- The tensor with the components of `x`, indexed by `J` (given by the expected type). -/
@[inline] def toTensor (x : SmallTensor R s) : Tensor R J :=
  Tensor.ofFn fun j => x.get (TensorIndexType.toFinHTuple j)

/-- The small tensor with the components of `t`. -/
@[inline] def ofTensor (t : Tensor R J) : SmallTensor R s :=
  SmallTensor.ofFn fun i => t[TensorIndexType.fromFinHTuple (I := J) i]

@[simp] theorem getElem_toTensor (x : SmallTensor R s) (j : J) :
    (SmallTensor.toTensor (J := J) x)[j] = x[TensorIndexType.toFinHTuple j] :=
  Tensor.getElem_ofFn _ _

@[simp] theorem getElem_ofTensor (t : Tensor R J) (i : FinHTuple s) :
    (ofTensor t : SmallTensor R s)[i] = t[TensorIndexType.fromFinHTuple (I := J) i] :=
  SmallTensorOps.get_ofFn _ _

omit [TensorIndexType J nJ r s] in
@[simp] theorem getElem_ofTensor_nat [TensorIndexType J nJ .leaf h(n)] (t : Tensor R J)
    (i : ℕ) (hi : i < n) :
    (ofTensor t : SmallTensor R h(n))[i] = t[TensorIndexType.fromFinHTuple (I := J) (ix1 ⟨i, hi⟩)] :=
  SmallTensorOps.get_ofFn _ _

omit [TensorIndexType J nJ r s] in
@[simp] theorem getElem_ofTensor_nat₂ [TensorIndexType J nJ (.prod .leaf .leaf) h(m, n)]
    (t : Tensor R J) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (ofTensor t : SmallTensor R h(m, n))[i, j] =
      t[TensorIndexType.fromFinHTuple (I := J) (ix2 ⟨i, hi⟩ ⟨j, hj⟩)] :=
  SmallTensorOps.get_ofFn _ _

@[simp] theorem ofTensor_toTensor (x : SmallTensor R s) :
    ofTensor (SmallTensor.toTensor (J := J) x) = x := by
  apply ext
  intro i
  simp

@[simp] theorem toTensor_ofTensor (t : Tensor R J) :
    SmallTensor.toTensor (ofTensor t : SmallTensor R s) = t := by
  apply Tensor.ext
  intro j
  simp

/-! ### Zero-copy -/

section ZeroCopy

variable {I : Type} {nI : Nat} [IndexType I nI]

/-- A tensor of tensors as a tensor of small tensors: the same storage, shared. -/
@[inline] def ofTensors (t : Tensor (Tensor R J) I) : Tensor (SmallTensor R s) I :=
  ⟨t.data, by
    rw [t.size_data, flatLength_one, TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := r)]⟩

/-- A tensor of small tensors as a tensor of tensors: the same storage, shared. -/
@[inline] def toTensors (t : Tensor (SmallTensor R s) I) : Tensor (Tensor R J) I :=
  ⟨t.data, by
    rw [t.size_data, flatLength_one, TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := r)]⟩

@[simp] theorem data_ofTensors (t : Tensor (Tensor R J) I) :
    (ofTensors t : Tensor (SmallTensor R s) I).data = t.data := rfl

@[simp] theorem data_toTensors (t : Tensor (SmallTensor R s) I) :
    (SmallTensor.toTensors (J := J) t).data = t.data := rfl

@[simp] theorem toTensors_ofTensors (t : Tensor (Tensor R J) I) :
    SmallTensor.toTensors (ofTensors t : Tensor (SmallTensor R s) I) = t := rfl

@[simp] theorem ofTensors_toTensors (t : Tensor (SmallTensor R s) I) :
    ofTensors (SmallTensor.toTensors (J := J) t) = t := rfl

/-! ### The element law -/

/-- Component `k` of the small tensor stored at `i` is the stored scalar at `toFin i * numel s + k`:
the small tensors are stored row-major. -/
theorem get_getElem_eq_array_get (t : Tensor (SmallTensor R s) I) (i : I) (k : Fin s.numel) :
    t[i][unflatten k] = ArrayType.get t.data ((toFin i).1 * s.numel + k.1)
      (t.lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right (toFin i).2 k.2)) := by
  have := HasFlatRepr.getComp_get_eq_array_get (X := SmallTensor R s) (Ks := Ks)
    t.data (Tensor.offset (nX := s.numel) i) k.1 (t.offset_add_width_le_size i) k.2
  rw [getComp_eq_getElem] at this
  exact this

/-- The scalar count of a tensor of small matrices: `nI * (m * n)`, in the type of `flat`. -/
theorem size_flat_blocks (t : Tensor (SmallTensor R h(m, n)) I) :
    ArrayType.size t.flat.data = nI * (m * n) := by
  rw [t.flat.size_data]; simp

/-- The position of entry `(a, b)` of block `k` is below the scalar count (the NumLean bound
`Nat.mul_add_lt_mul_of_lt_of_lt_right`, twice, with the sum associated as in the
statements below). -/
theorem blockIndex_lt {nI m n k a b : Nat} (hk : k < nI) (ha : a < m) (hb : b < n) :
    k * (m * n) + a * n + b < nI * (m * n) := by
  rw [Nat.add_assoc]
  exact Nat.mul_add_lt_mul_of_lt_of_lt_right hk (Nat.mul_add_lt_mul_of_lt_of_lt_right ha hb)

/-- Entry `(a, b)` of the block stored at `i` is the flat scalar at `toFin i * (m * n) + a * n + b`. -/
theorem getElem_getElem_eq_getElem_flat (t : Tensor (SmallTensor R h(m, n)) I) (i : I) (a b : Nat)
    (ha : a < m) (hb : b < n) :
    t[i][a, b] = t.flat[(toFin i).1 * (m * n) + a * n + b]'(blockIndex_lt (toFin i).2 ha hb) := by
  have h := get_getElem_eq_array_get (Ks := Ks) t i (flatIndex (ix2 ⟨a, ha⟩ ⟨b, hb⟩))
  rw [unflatten_flatIndex] at h
  have e : (flatIndex (ix2 ⟨a, ha⟩ ⟨b, hb⟩)).1 = a * n + b := by
    rfl
  refine h.trans ((ArrayType.get_congr t.data ?_ _ _).trans (get_data_eq_getElem_flat t _
    (by rw [t.size_data]; exact blockIndex_lt (toFin i).2 ha hb)))
  rw [e, Nat.add_assoc]
  rfl

/-- Component `j` of the tensor stored at `i` is the stored scalar at `toFin i * nJ + toFin j`. -/
theorem getElem_getElem_eq_array_get (t : Tensor (Tensor R J) I) (i : I) (j : J) :
    t[i][j] = ArrayType.get t.data ((toFin i).1 * nJ + (toFin j).1)
      (t.lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right (toFin i).2 (toFin j).2)) := by
  refine Eq.trans ?_ (Tensor.getComp_getElem_eq_get t i (toFin j).1 (toFin j).2)
  change ArrayType.get t[i].data ((toFin j).1 * 1) _ = ArrayType.get t[i].data (toFin j).1 _
  exact ArrayType.get_congr _ (Nat.mul_one _) _ _

variable [TensorIndexType.RowMajor J nJ r s]

/-- The flat position of the `J`-index of a multi-index is its row-major offset. -/
theorem toFin_fromFinHTuple_eq_flatIndex (j : FinHTuple s) :
    (toFin (TensorIndexType.fromFinHTuple (I := J) j)).1 = (flatIndex j).1 := by
  rw [TensorIndexType.RowMajor.toFin_eq_rowMajorIndex (I := J), flatIndex_eq_toFin]
  exact congrArg (fun k : FinHTuple s => (IndexType.toFin k).1)
    (TensorIndexType.toFinHTuple_fromFinHTuple (I := J) j)

/-- The element `i` of a tensor of tensors, converted, is the element `i` of its zero-copy
conversion. -/
theorem getElem_ofTensors (t : Tensor (Tensor R J) I) (i : I) :
    (ofTensors t)[i] = ofTensor t[i] := by
  have hJ : nJ = s.numel := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := r)
  apply ext
  intro j
  have h := get_getElem_eq_array_get (Ks := Ks) (ofTensors t) i (flatIndex j)
  rw [unflatten_flatIndex] at h
  rw [getElem_ofTensor, getElem_getElem_eq_array_get, h]
  exact ArrayType.get_congr _ (by rw [toFin_fromFinHTuple_eq_flatIndex, hJ]) _ _

/-- The element `i` of a tensor of small tensors, converted, is the element `i` of its zero-copy
conversion. -/
theorem getElem_toTensors (t : Tensor (SmallTensor R s) I) (i : I) :
    (toTensors t : Tensor (Tensor R J) I)[i] = toTensor t[i] := by
  have hJ : nJ = s.numel := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := r)
  apply Tensor.ext
  intro j
  have h := get_getElem_eq_array_get (Ks := Ks) t i (flatIndex (TensorIndexType.toFinHTuple j))
  rw [unflatten_flatIndex] at h
  rw [getElem_toTensor, h, getElem_getElem_eq_array_get]
  have h1 : (toFin j).1 = (flatIndex (TensorIndexType.toFinHTuple j)).1 := by
    rw [← toFin_fromFinHTuple_eq_flatIndex (J := J), TensorIndexType.fromFinHTuple_toFinHTuple]
  exact ArrayType.get_congr _ (by rw [h1]; exact congrArg (fun m => (toFin i).1 * m + _) hJ) _ _

end ZeroCopy

end SmallTensor

end NumLean
