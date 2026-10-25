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
* `set` writes the block with `Tensor.writeBlock`, a `USize` loop of `ArrayType.uset` at run time;
* `push` appends the storage of the sub-tensor.

The instance needs `Ks : Type` (the block type of `ArrayType.ofFnBlocks` lives in universe 0).
-/

@[expose] public section

namespace NumLean

namespace Tensor

variable {X : Type u} {I : Type v}
    {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    [IndexType I nI]

/-! ### Writing a block in place -/

section WriteBlock

variable {Ls : Type} {L : Type w} [ArrayType Ls L]

/-- `ks[off + j] := src[j]` for `j` from the current index to `m`, with `USize` offsets. -/
@[specialize] unsafe def writeBlockLoop (src : Ls) (off m : USize) (ks : Ls) (j : USize) : Ls :=
  if j < m then
    writeBlockLoop src off m (ArrayType.uset ks (off + j) (ArrayType.uget src j lcProof) lcProof)
      (j + 1)
  else ks

/-- Run-time body of `writeBlock`: the bounds hold at every call, and arrays have fewer than
`USize.size` elements. -/
@[inline] unsafe def writeBlockImpl (src ks : Ls) (off m : Nat) : Ls :=
  writeBlockLoop src off.toUSize m.toUSize ks 0

/-- Write `src[0], …, src[j - 1]` at `off, …, off + j - 1` of `ks` (positions out of range are
skipped, the callers keep everything in range). Run time: `writeBlockImpl`. -/
@[implemented_by writeBlockImpl]
def writeBlock (src ks : Ls) (off : Nat) : Nat → Ls
  | 0 => ks
  | j + 1 =>
    let ks' := writeBlock src ks off j
    if h : j < ArrayType.size src ∧ off + j < ArrayType.size ks' then
      ArrayType.set ks' (off + j) (ArrayType.get src j h.1) h.2
    else ks'

@[simp] theorem size_writeBlock (src ks : Ls) (off j : Nat) :
    ArrayType.size (writeBlock src ks off j) = ArrayType.size ks := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [writeBlock]
    split <;> simp [ih]

/-- Positions outside the written block are unchanged. -/
theorem get_writeBlock_of_not_mem (src ks : Ls) (off j i : Nat) (hi : i < ArrayType.size ks)
    (h : i < off ∨ off + j ≤ i) :
    ArrayType.get (writeBlock src ks off j) i (by simpa using hi) = ArrayType.get ks i hi := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [writeBlock]
    split
    · rename_i hb
      rw [ArrayType.get_set_ne _ _ _ _ _ (by omega)]
      exact ih (by omega)
    · exact ih (by omega)

/-- Position `off + k` of the written block is `src[k]`. -/
theorem get_writeBlock_of_mem (src ks : Ls) (off j k : Nat) (hk : k < j)
    (hj : j ≤ ArrayType.size src) (hoff : off + j ≤ ArrayType.size ks)
    (hi : off + k < ArrayType.size ks) :
    ArrayType.get (writeBlock src ks off j) (off + k) (by simpa using hi) =
      ArrayType.get src k (by omega) := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [writeBlock]
    have hb : j < ArrayType.size src ∧ off + j < ArrayType.size (writeBlock src ks off j) := by
      simp only [size_writeBlock]; omega
    split
    · by_cases hkj : k = j
      · subst hkj
        simp
      · rw [ArrayType.get_set_ne _ _ _ _ _ (by omega)]
        exact ih (by omega) (by omega) (by omega)
    · rename_i hb'
      exact absurd hb hb'

end WriteBlock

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

/-- Component `j` of a tensor: element `j` of its storage. -/
@[inline] def blockComp (t : Tensor X I) (j : Fin (nI * nX)) : K :=
  ArrayType.get t.data j.1 (by rw [t.size_data]; exact j.2)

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
  set ks off x h := writeBlock x.data ks off (nI * nX)
  size_set := by intros; simp
  array_get_set_eq := by
    intro ks off i x hoff hi
    rw [flatLength_eq_mul] at hoff hi
    obtain ⟨k, rfl⟩ : ∃ k, i = off + k := ⟨i - off, by omega⟩
    have := get_writeBlock_of_mem x.data ks off (nI * nX) k (by omega)
      (by rw [x.size_data]) hoff (by omega)
    simpa using this
  array_get_set_ne := by
    intro ks off i x hoff hi hi'
    rw [flatLength_eq_mul] at hoff hi
    exact get_writeBlock_of_not_mem x.data ks off (nI * nX) i hi' (by omega)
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
