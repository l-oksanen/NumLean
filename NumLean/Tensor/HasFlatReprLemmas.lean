/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.HasFlatRepr

/-!
# Lemmas of the flat representation of tensors

The theorems about `Tensor/HasFlatRepr.lean`, in the namespace `NumLean.Tensor.Lemmas`:
`flatLength_one`, `blockComp_eq_flatEquiv`, and the application lemmas of `equivFun` and
`flatEquiv`, and the flat vector `HasFlatRepr.toVector` of a tensor of scalars
(`HasFlatRepr.getElem_toVector_tensor`, `getElem_toArray_fin`, `ofVector_toVector_tensor`).
`flatLength_eq_mul`, the proof obligation of the instance, is in `Tensor/HasFlatRepr.lean`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean

namespace Tensor.Lemmas

section Equiv

variable {X : Type u} {I : Type v}
    {Ks : Type w} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    [IndexType I nI]

@[simp]
theorem equivFun_apply (x : Tensor X I) (i : I) : equivFun x i = x[i] := rfl

@[simp]
theorem equivFun_symm_apply (f : I → X) : equivFun.symm f = Tensor.ofFn f := rfl

@[simp]
theorem flatEquiv_apply_get (x : Tensor X I) (k : Fin (nI * nX)) :
    flatEquiv x k = ArrayType.get x.data k.1 (lt_size_data x k.2) := rfl

@[simp]
theorem flatEquiv_symm_apply_data (f : Fin (nI * nX) → K) :
    (flatEquiv.symm f : Tensor X I).data = ArrayType.ofFn (nI * nX) f := rfl

end Equiv

variable {X : Type u} {I : Type v}
    {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    [IndexType I nI]

theorem flatLength_one (n : Nat) : flatLength n 1 = n := rfl

theorem blockComp_eq_flatEquiv (t : Tensor X I) (j : Fin (nI * nX)) :
    blockComp t j = flatEquiv t j := rfl

/-! ### The flat vector of a tensor of scalars

`HasFlatRepr.toVector x` of a tensor of scalars, read without unfolding the instance: it holds the
storage `x.toArray` (`HasFlatRepr.toArray_toVector_tensor`), so its entries are `x.toArray[k]`
(`HasFlatRepr.getElem_toVector_tensor`), which are the entries of `x` at a `Fin n` index
(`getElem_toArray_fin`), and `Tensor.ofVector` of it is `x` again (`ofVector_toVector_tensor`). -/

section ScalarFlatVector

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

end ScalarFlatVector

end Tensor.Lemmas

end NumLean
