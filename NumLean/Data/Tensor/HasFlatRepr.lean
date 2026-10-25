module

public import NumLean.Data.Tensor.Basic

/-!
# Tensors as elements of tensors

`Tensor X I` is a value with `nI * nX` scalar components, stored in the same storage `Ks` as `X`.
Its flat length is stated as `flatLength nI nX`, which is `nI` by definition for scalar elements
(`nX = 1`) and `nI * nX` otherwise (`flatLength_eq_mul`).
A tensor of tensors is therefore one flat storage, and `Tensor.curry`/`uncurry` (in
`NumLean/Data/Tensor/Reshape.lean`) reinterpret it without copying.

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

variable {X : Type u} {I : Type v}
    {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    [IndexType I nI]

/-! ### Reading a block -/

/-- Run-time body of `readBlock`: one `ArrayType.ofFnBlocks` on uninitialised memory with a single
block, whose value is the `USize` offset (computed once); each component is an `ArrayType.uget` at
the offset plus `k`, with no `Nat` arithmetic per element. The block lies in range by the
hypothesis of `readBlock`, and arrays have fewer than `USize.size` elements.
The size of the result, `nI * nX`, is the number of components `ofFnBlocks` writes (`size_data` by
`lcProof`). -/
@[inline] unsafe def readBlockImpl (ks : Ks) (off : Nat) (_h : off + nI * nX ≤ ArrayType.size ks) :
    Tensor X I :=
  { data := ArrayType.ofFnBlocks 1 (nI * nX) (fun _ => off.toUSize)
      (fun base k => ArrayType.uget ks (base + k.val.toUSize) lcProof)
    size_data := lcProof }

/-- The sub-tensor stored at the components `off, …, off + nI * nX - 1` of `ks`. Run time:
`readBlockImpl`. -/
@[implemented_by readBlockImpl]
def readBlock (ks : Ks) (off : Nat) (h : off + nI * nX ≤ ArrayType.size ks) : Tensor X I :=
  { data := ArrayType.ofFn (nI * nX) fun k => ArrayType.get ks (off + k.1) (by omega)
    size_data := by simp }

/-! ### The flat length -/

/-- The number of scalar components of a `Tensor X I` with `nI` indices and `nX` components per
element: `nI * nX`, but `nI` itself when `nX = 1`, by definition. So the length of a tensor of
scalars is `nI` (`Float64^[I] ↦ nI`, `Float64^[I, J] ↦ nI * nJ`, `Float64^[I] × Float64^[J] ↦ nI + nJ`)
and numerals evaluate. -/
def flatLength (nI : Nat) : Nat → Nat
  | 1 => nI
  | nX => nI * nX

@[simp] theorem flatLength_one (n : Nat) : flatLength n 1 = n := rfl

theorem flatLength_eq_mul (nI nX : Nat) : flatLength nI nX = nI * nX := by
  unfold flatLength
  split <;> simp

/-! ### The instance -/

/-- The block function of `ofFnBlocks` in the instance: component `j` of a tensor, element `j` of
its storage. It is `flatEquiv t j` (`blockComp_eq_flatEquiv`), but a plain `@[inline]` function: with
`flatEquiv` itself as the block function, the compiled `ofFn` and `replicate` of a tensor of
tensors build the `Equiv` structure (closures and an `ofUFn` loop for its inverse) and call it
through a closure for every block. -/
@[inline] def blockComp (t : Tensor X I) (j : Fin (nI * nX)) : K :=
  ArrayType.get t.data j.1 (t.lt_size_data j.2)

theorem blockComp_eq_flatEquiv (t : Tensor X I) (j : Fin (nI * nX)) :
    blockComp t j = flatEquiv t j := rfl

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
