module

public import NumLean.Tensor.HasFlatRepr

/-!
# Lemmas of tensors as flat values

The flat vector of a tensor of scalars, `HasFlatRepr.toVector x` (the instance
`instHasFlatReprTensor` of `NumLean/Tensor/HasFlatRepr.lean`), read without unfolding the instance:
it holds the storage `x.toArray` (`HasFlatRepr.toArray_toVector_tensor`), so its entries are
`x.toArray[k]` (`HasFlatRepr.getElem_toVector_tensor`), which are the entries of `x` at a `Fin n`
index (`getElem_toArray_fin`), and `Tensor.ofVector` of it is `x` again (`ofVector_toVector_tensor`).
-/

@[expose] public section

namespace NumLean

namespace Tensor

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {I : Type v} {n : Nat}
  [IndexType I n]

/-- The flat vector of a tensor of scalars holds its storage, `x.toArray`. -/
@[simp]
theorem _root_.NumLean.HasFlatRepr.toArray_toVector_tensor (x : Tensor R I) :
    (HasFlatRepr.toVector (Ks := Rs) x).toArray = x.toArray :=
  rfl

/-- Entry `k` of the flat vector of a tensor of scalars is entry `k` of its storage. -/
@[simp]
theorem _root_.NumLean.HasFlatRepr.getElem_toVector_tensor (x : Tensor R I) (k : Nat)
    (hk : k < n) :
    (HasFlatRepr.toVector (Ks := Rs) x)[k]'hk = x.toArray[k]'(by rw [size_toArray]; exact hk) :=
  rfl

/-- Entry `k` of the storage of a tensor of scalars over `Fin n` is the entry at `k`. -/
theorem getElem_toArray_fin (x : Tensor R (Fin n)) (k : Nat) (hk : k < x.toArray.size) :
    x.toArray[k] = x[(⟨k, by rw [size_toArray] at hk; exact hk⟩ : Fin n)] := by
  have h := getElem_ofArray (I' := Fin n) x.toArray (size_toArray x)
    ⟨k, by rw [size_toArray] at hk; exact hk⟩
  simp only [ofArray_toArray] at h
  rw [h]
  rfl

/-- `Tensor.ofVector` of the flat vector of a tensor of scalars over `Fin n` is the tensor. -/
@[simp]
theorem ofVector_toVector_tensor (x : Tensor R (Fin n)) :
    (ofVector (HasFlatRepr.toVector (Ks := Rs) x) : Tensor R (Fin n)) = x := by
  apply ext
  intro i
  rw [getElem_ofVector]
  exact (getElem_toArray_fin x i.1 (by rw [size_toArray]; exact i.2)).trans rfl

end Tensor

end NumLean
