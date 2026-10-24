module

public import NumLean.Data.STensor.HasFlatRepr
public import NumLean.Data.STensor.GetElem
public import NumLean.Data.Tensor.HasFlatRepr
public import NumLean.Interfaces.TensorIndexType

/-!
# Conversions between `R^[…]` and `STensor R s`

A tensor `Tensor R J` indexed by a tensor index type `J` of shape `s` (`TensorIndexType J nJ r s`:
`Fin n` for `h(n)`, `Fin m × Fin n` for `h(m, n)`, `Unit`, products, and `FinHTuple s` itself) and
the small tensor `STensor R s` hold the same components. `J` is implicit and comes from the
expected type or from the argument: `(x.toTensor : Float^[3, 3])`, `STensor.ofTensor (t : Float^[3])`.

Element-wise: `STensor.toTensor` and `STensor.ofTensor` rebuild the value from its components
(`Tensor.ofFn` of `get` at `toFinHTuple`, `STensor.ofFn` of `getElem` at `fromFinHTuple`). They are
mutually inverse (`ofTensor_toTensor`, `toTensor_ofTensor`), generically in the scalar. At `ℝ`
neither is the identity: the small tensor is the function model and the tensor is a packed array.

Zero-copy: a tensor of tensors `(R^[s])^[n] = Tensor (Tensor R J) I` and a tensor of small tensors
`(STensor R s)^[n] = Tensor (STensor R s) I` are both one flat storage of `nI * numel s` scalars
(`nJ = numel s`, `size_eq_shape_size`), so `STensor.ofTensors` and `STensor.toTensors` only change
the type: the result shares `.data` (`data_ofTensors`, `rfl`). The size proof is the only work.
`Tests/STensorConvert.lean` checks the sharing with `ptrAddrUnsafe`, and the agreement of the
elements at run time.

A fallback element read from a packed tensor, `(ofTensors t)[i]`, copies `numel s` scalars
(`HasFlatRepr.get` returns an owning value); the whole-buffer conversion does not.
-/

@[expose] public section

namespace NumLean

open Tensor

namespace STensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank} {s : Shape r}
  {Ks : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks]
  {J : Type} {nJ : Nat} [IndexType J nJ] [TensorIndexType J nJ r s]

/-! ### Element-wise -/

/-- The tensor with the components of `x`, indexed by `J` (given by the expected type). -/
@[inline] def toTensor (x : STensor R s) : Tensor R J :=
  Tensor.ofFn fun j => x.get (TensorIndexType.toFinHTuple j)

/-- The small tensor with the components of `t`. -/
@[inline] def ofTensor (t : Tensor R J) : STensor R s :=
  STensor.ofFn fun i => t[TensorIndexType.fromFinHTuple (I := J) i]

@[simp] theorem getElem_toTensor (x : STensor R s) (j : J) :
    (STensor.toTensor (J := J) x)[j] = x.get (TensorIndexType.toFinHTuple j) :=
  Tensor.getElem_ofFn _ _

@[simp] theorem get_ofTensor (t : Tensor R J) (i : FinHTuple s) :
    (ofTensor t : STensor R s).get i = t[TensorIndexType.fromFinHTuple (I := J) i] :=
  get_ofFn _ _

@[simp] theorem getElem_ofTensor (t : Tensor R J) (i : FinHTuple s) :
    (ofTensor t : STensor R s)[i] = t[TensorIndexType.fromFinHTuple (I := J) i] :=
  get_ofFn _ _

@[simp] theorem ofTensor_toTensor (x : STensor R s) :
    ofTensor (STensor.toTensor (J := J) x) = x := by
  apply ext
  intro i
  simp

@[simp] theorem toTensor_ofTensor (t : Tensor R J) :
    STensor.toTensor (ofTensor t : STensor R s) = t := by
  apply Tensor.ext
  intro j
  simp

/-! ### Zero-copy -/

section ZeroCopy

variable {I : Type} {nI : Nat} [IndexType I nI]

/-- A tensor of tensors as a tensor of small tensors: the same storage, shared. -/
@[inline] def ofTensors (t : Tensor (Tensor R J) I) : Tensor (STensor R s) I :=
  ⟨t.data, by
    rw [t.size_data, flatLength_one, TensorIndexTypeOfRank.size_eq_shape_size (I := J) (rank := r)]⟩

/-- A tensor of small tensors as a tensor of tensors: the same storage, shared. -/
@[inline] def toTensors (t : Tensor (STensor R s) I) : Tensor (Tensor R J) I :=
  ⟨t.data, by
    rw [t.size_data, flatLength_one, TensorIndexTypeOfRank.size_eq_shape_size (I := J) (rank := r)]⟩

@[simp] theorem data_ofTensors (t : Tensor (Tensor R J) I) :
    (ofTensors t : Tensor (STensor R s) I).data = t.data := rfl

@[simp] theorem data_toTensors (t : Tensor (STensor R s) I) :
    (STensor.toTensors (J := J) t).data = t.data := rfl

@[simp] theorem toTensors_ofTensors (t : Tensor (Tensor R J) I) :
    STensor.toTensors (ofTensors t : Tensor (STensor R s) I) = t := rfl

@[simp] theorem ofTensors_toTensors (t : Tensor (STensor R s) I) :
    ofTensors (STensor.toTensors (J := J) t) = t := rfl

end ZeroCopy

end STensor

end NumLean
