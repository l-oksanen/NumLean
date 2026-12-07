/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas

/-!
# The `ArrayType` instance of `Array`

`Array K` is its own specification storage: the instance `ArrayType (Array K) K`, used at `ℝ` and
`ℂ`. `copyRange` is the in-place loop `ArrayType.copyRangeLoop`, with its invariants
`ArrayType.size_copyRangeLoop`, `ArrayType.getElem_copyRangeLoop` and `ArrayType.copyRangeLoop_zero`
(the loop equals the `extract`/`++` specification). It serves the class in
`NumLean/Interface/ArrayType.lean`; the lemmas of the class are in
`NumLean/Interface/ArrayTypeLemmas.lean`.
-/

@[expose] public section

namespace NumLean

universe w

/-! ### `copyRange` on `Array`

An in-place `O(len)` loop (`Array.setIfInBounds` on an exclusive `dst`), not `extract`/`++`: a
small run copied into a large exclusive array does not copy the array. -/

namespace ArrayType

/-- `dst[dstOff + j] := src[srcOff + j]` for `k ≤ j < len`. -/
def copyRangeLoop {K : Type w} (src : Array K) (srcOff dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (k : Nat) (dst : Array K) : Array K :=
  if h : k < len then
    copyRangeLoop src srcOff dstOff len hsrc (k + 1)
      (dst.setIfInBounds (dstOff + k) (src[srcOff + k]'(by omega)))
  else dst
termination_by len - k

theorem size_copyRangeLoop {K : Type w} (src : Array K) (srcOff dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (k : Nat) (dst : Array K) :
    (copyRangeLoop src srcOff dstOff len hsrc k dst).size = dst.size := by
  unfold copyRangeLoop
  split
  · rw [size_copyRangeLoop]; simp
  · rfl
termination_by len - k

theorem getElem_copyRangeLoop {K : Type w} (src : Array K) (srcOff dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (k : Nat) (dst : Array K) (i : Nat)
    (hi : i < (copyRangeLoop src srcOff dstOff len hsrc k dst).size) :
    (copyRangeLoop src srcOff dstOff len hsrc k dst)[i] =
      if h : dstOff + k ≤ i ∧ i < dstOff + len then src[i - dstOff + srcOff]'(by omega)
      else dst[i]'(by rwa [size_copyRangeLoop] at hi) := by
  have hi' : i < dst.size := by rwa [size_copyRangeLoop] at hi
  unfold copyRangeLoop
  split
  · next hk =>
    rw [getElem_copyRangeLoop, Array.getElem_setIfInBounds hi']
    split <;> split <;> (try split) <;> first | omega | rfl | (congr 1; omega)
  · next hk =>
    split <;> first | omega | rfl
termination_by len - k

theorem copyRangeLoop_zero {K : Type w} (src : Array K) (srcOff : Nat) (dst : Array K)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) :
    copyRangeLoop src srcOff dstOff len hsrc 0 dst =
      dst.extract 0 dstOff ++ src.extract srcOff (srcOff + len) ++
        dst.extract (dstOff + len) dst.size := by
  apply Array.ext
  · simp only [size_copyRangeLoop, Array.size_append, Array.size_extract]; omega
  · intro i h₁ h₂
    rw [getElem_copyRangeLoop]
    simp only [Array.getElem_append, Array.getElem_extract, Array.size_extract, Array.size_append]
    have e₁ : min dstOff dst.size = dstOff := Nat.min_eq_left (by omega)
    have e₂ : min (srcOff + len) src.size = srcOff + len := Nat.min_eq_left hsrc
    simp only [e₁, e₂, Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left]
    split <;> split <;> (try split) <;> first | omega | (congr 1 <;> omega)

end ArrayType

/-- The construction of the instance `ArrayType (Array K) K` (declared in
`Interface/Host/Array.lean`). -/
@[instance_reducible] def Internal.instArrayTypeArray {K : Type w} : ArrayType (Array K) K where
  toArray xs := xs
  ofArray a := a
  toArray_ofArray _ := rfl
  ofArray_toArray _ := rfl
  size xs := xs.size
  size_eq _ := rfl
  get xs i h := xs[i]
  get_eq _ _ _ := rfl
  uget xs i h := xs.uget i h
  uget_eq _ _ _ := rfl
  set xs i x h := xs.set i x h
  toArray_set _ _ _ _ := rfl
  uset xs i x h := xs.uset i x h
  uset_eq _ _ _ _ := rfl
  push xs x := xs.push x
  toArray_push _ _ := rfl
  pop xs := xs.pop
  toArray_pop _ := rfl
  append xs ys := xs ++ ys
  toArray_append _ _ := rfl
  swap xs i j hi hj := xs.swap i j hi hj
  toArray_swap _ _ _ _ _ := rfl
  replicate m x := Array.replicate m x
  toArray_replicate _ _ := rfl
  emptyWithCapacity c := Array.emptyWithCapacity c
  toArray_emptyWithCapacity _ := rfl
  copyRange src srcOff dst dstOff len hsrc _ :=
    ArrayType.copyRangeLoop src srcOff dstOff len hsrc 0 dst
  toArray_copyRange src srcOff dst dstOff len hsrc hdst :=
    ArrayType.copyRangeLoop_zero src srcOff dst dstOff len hsrc hdst
  ofFn m f := Array.ofFn f
  toArray_ofFn _ _ := rfl
  toArray_ofFnBlocks_size :=
    ArrayType.toArray_size_ofFnBlocks_default (toArray := fun xs => xs)
      (ofFn := fun _ f => Array.ofFn f) (fun _ _ => rfl)
  getElem_toArray_ofFnBlocks :=
    ArrayType.getElem_toArray_ofFnBlocks_default (toArray := fun xs => xs)
      (ofFn := fun _ f => Array.ofFn f) (fun _ _ => rfl)

attribute [local instance] Internal.instArrayTypeArray

end NumLean
