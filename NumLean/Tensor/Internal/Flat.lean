/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.HasFlatReprLemmas

/-!
# Flat access to the storage of a tensor

`flat` and `ofFlat` reinterpret the storage of a tensor as a tensor of scalars, `uget` and `uset`
read and write a component by its flat `USize` index, and `flatEquiv_apply` relates the coordinates
`flatEquiv x k` to the entries of the flat view.
-/

@[expose] public section

namespace NumLean

namespace Tensor

open NumLean.Tensor.Lemmas

variable {X : Type u} {I : Type v}
    {Ks K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-! ### Flat views and flat access

The scalar components of a tensor are a tensor of scalars: `flat` and `ofFlat` reinterpret the same
storage, only the size proof changes. `uget` and `uset` read and write a component by its flat
`USize` index. -/

section Flat

variable [HasDefaultFlatRepr K Ks]

/-- The scalar components of `xs`, in storage order, as a tensor of scalars. -/
@[inline]
def flat (xs : Tensor X I) : Tensor K (Fin (nI * nX)) :=
  { data := xs.data, size_data := by rw [xs.size_data, Nat.mul_one] }

/-- Group a tensor of scalars into values of `X`. -/
@[inline]
def ofFlat (xs : Tensor K (Fin (nI * nX))) : Tensor X I :=
  { data := xs.data, size_data := by have := xs.size_data; rwa [Nat.mul_one] at this }

@[simp] theorem Lemmas.data_flat (xs : Tensor X I) : (flat xs).data = xs.data := rfl

@[simp] theorem Lemmas.data_ofFlat (xs : Tensor K (Fin (nI * nX))) :
    (ofFlat (X := X) (I := I) xs).data = xs.data := rfl

@[simp]
theorem Lemmas.flat_ofFlat (xs : Tensor K (Fin (nI * nX))) : flat (ofFlat (X := X) (I := I) xs) = xs :=
  rfl

@[simp]
theorem Lemmas.ofFlat_flat (xs : Tensor X I) : ofFlat (flat xs) = xs := rfl

/-- Component `k` of `xs` is element `k` of its storage. -/
theorem Lemmas.getElem_flat (xs : Tensor X I) (k : Fin (nI * nX)) :
    (flat xs)[(k : Fin (nI * nX))] = ArrayType.get xs.data k.1 (lt_size_data xs k.2) := by
  simp [getElem_eq_get, get, flat, offset, IndexType.toFin]
  rfl

/-- Element `k` of the storage is entry `k` of the flat view. -/
theorem Lemmas.get_data_eq_getElem_flat (x : Tensor X I) (k : Nat) (hk : k < ArrayType.size x.data) :
    ArrayType.get x.data k hk = x.flat[k]'(by rw [x.size_data] at hk; exact hk) :=
  (ArrayType.get_congr x.data (Nat.mul_one k) _ _).symm

end Flat

section ScalarFlat

variable {R Rs : Type _} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {I' : Type _} {n : Nat}
  [IndexType I' n]

/-- The entry of a tensor of scalars at `i` is the entry `toFin i` of its flat view (the cast
`n * 1 = n` hidden). -/
theorem Lemmas.getElem_eq_getElem_flat (A : Tensor R I') (i : I') :
    A[i] = A.flat[(toFin i).1]'(by have := (toFin i).2; omega) :=
  rfl

/-- Entry `i` of a tensor of scalars over `Fin n` is the element `i` of its storage. NumLean states the two
halves, `Tensor.Lemmas.getElem_eq_getElem_flat` and `Tensor.Lemmas.get_data_eq_getElem_flat`, through the flat view;
this is their composition, for the kernels that read and write the storage. -/
theorem Lemmas.getElem_eq_get_data {n : Nat} (z : Tensor R (Fin n)) (i : Fin n)
    (h : i.1 < ArrayType.size z.data) : z[i] = ArrayType.get z.data i.1 h := by
  rw [Tensor.Lemmas.getElem_eq_getElem_flat, Tensor.Lemmas.get_data_eq_getElem_flat]; rfl

end ScalarFlat

section FlatBridge

variable [HasDefaultFlatRepr K Ks]

/-- The one bridge between the coordinates `flatEquiv x k` and the entries `x.flat[k]` of the flat
view. -/
theorem Lemmas.flatEquiv_apply (x : Tensor X I) (k : Fin (nI * nX)) :
    flatEquiv x k = (x.flat : Tensor K (Fin (nI * nX)))[k] := by
  rw [flatEquiv_apply_get, getElem_flat]

end FlatBridge

/-- Two tensors of the same type have storages of the same size. -/
theorem Lemmas.lt_size_data_of {x : Tensor X I} (y : Tensor X I) {k : Nat}
    (hk : k < ArrayType.size x.data) : k < ArrayType.size y.data :=
  lt_size_data y (x.size_data ▸ hk)

/-- Component `i` of the storage, by a `USize` index. -/
@[inline]
def uget (xs : Tensor X I) (i : USize) (h : i.toNat < nI * nX) : K :=
  ArrayType.uget xs.data i (lt_size_data xs h)

/-- Replace component `i` of the storage, by a `USize` index. -/
@[inline]
def uset (xs : Tensor X I) (i : USize) (x : K) (h : i.toNat < nI * nX) : Tensor X I :=
  { data := ArrayType.uset xs.data i x (lt_size_data xs h)
    size_data := by rw [ArrayType.size_uset]; exact xs.size_data }

theorem Lemmas.uget_eq (xs : Tensor X I) (i : USize) (h : i.toNat < nI * nX) :
    xs.uget i h = ArrayType.get xs.data i.toNat (lt_size_data xs h) := by
  simp [uget]

theorem Lemmas.data_uset (xs : Tensor X I) (i : USize) (x : K) (h : i.toNat < nI * nX) :
    (xs.uset i x h).data = ArrayType.set xs.data i.toNat x (lt_size_data xs h) := by
  simp [uset]

theorem Lemmas.uget_uset_eq (xs : Tensor X I) (i : USize) (x : K) (h : i.toNat < nI * nX) :
    (xs.uset i x h).uget i h = x := by
  simp [uget, uset]

theorem Lemmas.uget_uset_ne (xs : Tensor X I) (i j : USize) (x : K) (hi : i.toNat < nI * nX)
    (hj : j.toNat < nI * nX) (hij : i ≠ j) :
    (xs.uset i x hi).uget j hj = xs.uget j hj := by
  simp only [uget, uset]
  exact ArrayType.uget_uset_ne _ _ _ _ _ hij _

section Flat

variable [HasDefaultFlatRepr K Ks]

theorem Lemmas.uget_eq_getElem_flat (xs : Tensor X I) (i : USize) (h : i.toNat < nI * nX) :
    xs.uget i h = (flat xs)[(⟨i.toNat, h⟩ : Fin (nI * nX))] := by
  rw [getElem_flat, uget_eq]

end Flat

end Tensor

end NumLean
