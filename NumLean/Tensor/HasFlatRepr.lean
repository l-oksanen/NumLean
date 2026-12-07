/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Internal.ReadBlock

/-!
# Tensors as elements of tensors

The flat representation of a tensor: `Tensor X I` as an element of a tensor (the `HasFlatRepr`
instance), and the two equivalences `equivFun` (with the function of the entries) and `flatEquiv`
(with the scalar coordinates of the storage). The theorems are in `Tensor/HasFlatReprLemmas.lean`.

`Tensor X I` is a value with `nI * nX` scalar components, stored in the same storage `Ks` as `X`.
Its flat length is stated as `flatLength nI nX`, which is `nI` by definition for scalar elements
(`nX = 1`) and `nI * nX` otherwise (`flatLength_eq_mul`).
A tensor of tensors is therefore one flat storage, and `Tensor.curry`/`uncurry` (in
`NumLean/Tensor/Operations.lean`) reinterpret it without copying.

* `get` builds the sub-tensor with one `ArrayType.ofFn`, `replicate` and `ofFn` with one
  `ArrayType.ofFnBlocks` (each sub-tensor is evaluated once, nothing is filled first);
* `set` writes the block with `ArrayType.copyRange` (one `memcpy` for `Buffer`, in place when the
  storage is exclusive);
* `push` appends the storage of the sub-tensor.

The instance needs `Ks : Type` (the block type of `ArrayType.ofFnBlocks` lives in universe 0).
-/

@[expose] public section

namespace NumLean

namespace Tensor

open Lemmas

/-! ### The equivalences -/

section Equiv

variable {X : Type u} {I : Type v}
    {Ks : Type w} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    [IndexType I nI]

/-- The canonical equivalence of a tensor with the function of its entries. -/
def equivFun : Tensor X I ≃ (I → X) where
  toFun x := fun i => x[i]
  invFun := Tensor.ofFn
  left_inv x := by ext i; simp
  right_inv f := by funext i; simp

/-- The canonical equivalence of a tensor with its flat scalar coordinates. -/
def flatEquiv : Tensor X I ≃ (Fin (nI * nX) → K) where
  toFun x k := ArrayType.get x.data k.1 (Lemmas.lt_size_data x k.2)
  invFun f := ⟨ArrayType.ofFn (nI * nX) f, ArrayType.size_ofFn ..⟩
  left_inv x := by
    apply Lemmas.data_ext
    intro k hk
    simp
  right_inv f := by
    funext k
    simp

end Equiv

variable {X : Type u} {I : Type v}
    {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    [IndexType I nI]

/-! ### The flat length -/

/-- The number of scalar components of a `Tensor X I` with `nI` indices and `nX` components per
element: `nI * nX`, but `nI` itself when `nX = 1`, by definition. So the length of a tensor of
scalars is `nI` (`Float64^[I] ↦ nI`, `Float64^[I, J] ↦ nI * nJ`, `Float64^[I] × Float64^[J] ↦ nI + nJ`)
and numerals evaluate. A nested `Tensor (Float64^[J]) I` has length `flatLength nI nJ`, equal to `nI * nJ`
by `flatLength_eq_mul` and not by `rfl`; a length written `n * 1` does not match in instance search.
Neither `flatLength_one` nor `flatLength_eq_mul` is `@[simp]`: a simp rewrite of `flatLength nJ 1` in
the instance index would stop the entry lemmas (`Tensor.Lemmas.getElem_ofFn`, …) from matching on tensors of
tensors. The tensor's own `size_data` is `nI * nX`; `Tests/Storage/FlatLength.lean` checks the lengths. -/
def flatLength (nI : Nat) : Nat → Nat
  | 1 => nI
  | nX => nI * nX

/-- The proof obligation of the instance below. -/
theorem Lemmas.flatLength_eq_mul (nI nX : Nat) : flatLength nI nX = nI * nX := by
  unfold flatLength
  split <;> simp

/-! ### The instance -/

/-- The block function of `ofFnBlocks` in the instance: component `j` of a tensor, element `j` of
its storage. It is `flatEquiv t j` (`Lemmas.blockComp_eq_flatEquiv`), but a plain `@[inline]` function: with
`flatEquiv` itself as the block function, the compiled `ofFn` and `replicate` of a tensor of
tensors build the `Equiv` structure (closures and an `ofUFn` loop for its inverse) and call it
through a closure for every block. -/
@[inline] def blockComp (t : Tensor X I) (j : Fin (nI * nX)) : K :=
  ArrayType.get t.data j.1 (Lemmas.lt_size_data t j.2)

instance instHasDefaultFlatReprTensor : HasDefaultFlatRepr (Tensor X I) Ks where

instance instHasFlatReprTensor : HasFlatRepr (Tensor X I) Ks (flatLength nI nX) where
  toVector x := ⟨ArrayType.toArray x.data, by simp [x.size_data, flatLength_eq_mul]⟩
  fromVector v := ⟨ArrayType.ofArray v.toArray, by simp [← flatLength_eq_mul]⟩
  left_inv := by intro x; simp
  right_inv := by intro v; simp
  getComp xs i h := ArrayType.get xs.data i (by rw [xs.size_data, ← flatLength_eq_mul]; exact h)
  getComp_spec := by intros; simp
  setComp xs i x h :=
    { data := ArrayType.set xs.data i x (by rw [xs.size_data, ← flatLength_eq_mul]; exact h)
      size_data := by simp [xs.size_data] }
  setComp_spec := by
    intro xs i x h
    simp only [Tensor.mk.injEq]
    apply ArrayType.toArray_injective
    simp
  get ks off h := readBlock ks off (by rw [← flatLength_eq_mul]; exact h)
  getComp_get_eq_array_get := by intros; simp [readBlock]
  set ks off x h :=
    ArrayType.copyRange x.data 0 ks off (nI * nX) (by simp [x.size_data])
      (by rw [← flatLength_eq_mul]; exact h)
  size_set := by intros; simp
  array_get_set_eq := by
    intro ks off i x hoff hi
    rw [flatLength_eq_mul] at hi
    rw [ArrayType.get_copyRange]
    split
    · exact ArrayType.get_congr _ (by omega) _ _
    · omega
  array_get_set_ne := by
    intro ks off i x hoff hi hi'
    rw [flatLength_eq_mul] at hi
    rw [ArrayType.get_copyRange]
    split
    · omega
    · rfl
  push ks x := ArrayType.append ks x.data
  size_push := by intros; simp [Tensor.size_data, flatLength_eq_mul]
  array_get_push_lt := by
    intro ks x i hi
    exact ArrayType.get_append_left ks x.data hi _
  array_get_push_eq := by
    intro ks x i hi
    rw [ArrayType.get_append_right ks x.data (Nat.le_add_right _ _) _]
    exact ArrayType.get_congr _ (by omega) _ _
  replicate n x := ArrayType.ofFnBlocks n (nI * nX) (fun _ => x) blockComp
  size_replicate := by intros; simp [flatLength_eq_mul]
  array_get_replicate := by
    intro n x i j hi hj
    have hj' : j < nI * nX := flatLength_eq_mul nI nX ▸ hj
    refine (ArrayType.get_congr _ (by rw [flatLength_eq_mul]) _ (by simp; tbounds)).trans ?_
    exact ArrayType.get_ofFnBlocks n (nI * nX) (fun _ => x) blockComp ⟨i, hi⟩ ⟨j, hj'⟩ _
  ofFn n f := ArrayType.ofFnBlocks n (nI * nX) f blockComp
  size_ofFn := by intros; simp [flatLength_eq_mul]
  array_get_ofFn := by
    intro n f i j hi hj
    have hj' : j < nI * nX := flatLength_eq_mul nI nX ▸ hj
    refine (ArrayType.get_congr _ (by rw [flatLength_eq_mul]) _ (by simp; tbounds)).trans ?_
    exact ArrayType.get_ofFnBlocks n (nI * nX) f blockComp ⟨i, hi⟩ ⟨j, hj'⟩ _

end Tensor

end NumLean
