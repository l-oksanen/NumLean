/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Interface.ArrayType
public import NumLean.Storage.IndexIntegerLemmas

/-!
# The gather kernel

`gatherKernel` builds, from a source `src : Ks` of `n * width` scalars and the store `s` of an index table of
`m` entries (each below `n`), the `m` blocks of `width` scalars whose block `k` is the source block `s[k]`. It
is written once over `[IndexInteger ι]` at the level of the storage `Ks` (no tensor, no `HasFlatRepr`), and the
dispatch (`Gather/Dispatch.lean`, the template of `Storage/Internal/IndexArray/WithStorage.lean` on one array)
specialises it to the three storages of the table (`UInt32`, `UInt64`, `Nat`).

It is one `ArrayType.ofFnBlocks`, which allocates the result once and fills it with no prior fill: the block
value of block `k` is the `USize` base `toUSize s[k] * width` of the source block, read from the store with
`uget`, and the components are `uget`s of the source at `base + j`. The base carries the proof that the block
is in range, so no read is unchecked without a reason: the entries of the store are below `n` (`hb`, from the
bound of the table through its link), and the size test made once before the loop (`hfit`) says that no
product or sum wraps. The kernel returns `none` where the test fails, and the caller runs the formula. Its law
is `Gather/KernelsSpec.lean`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger

variable {Ks : Type} {K : Type} [ArrayType Ks K] {ι : Type} [IndexInteger ι] {m n : Nat}

/-- The `m` blocks of `width` scalars of `src` (of `n * width` scalars) whose block `k` is the source block
`s[k]`, for the store `s` of an index table of `m` entries (`hs`, and `hm`: `m` fits a `USize`). `hb`: every
entry of `s` is below `n`. `none` if the block width, the size `n * width` of the source or the number of source
blocks `n` does not fit a `USize` (the test `hfit`, which makes the `USize` base of a block and the position of a
component exact). -/
@[specialize] def gatherKernel (s : Store ι) (hs : IndexInteger.size s = m) (hm : m < USize.size)
    (width : Nat) (src : Ks) (hsrc : ArrayType.size src = n * width)
    (hb : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s), toNat (IndexInteger.uget s k hk) < n) :
    Option Ks :=
  if hfit : width < USize.size ∧ n * width < USize.size ∧ n < USize.size then
    some <| ArrayType.ofFnBlocks m width
      (α := { b : USize // b.toNat + width ≤ ArrayType.size src })
      (fun i =>
        have hi : i.val.toUSize.toNat < IndexInteger.size s := by
          rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans i.2 hm)]; omega
        have he := hb i.val.toUSize hi
        have e1 : (toUSize (IndexInteger.uget s i.val.toUSize hi)).toNat =
            toNat (IndexInteger.uget s i.val.toUSize hi) :=
          toNat_toUSize _ (by have := hfit.2.2; omega)
        have hw : width.toUSize.toNat = width := USize.toNat_toUSize_of_lt width hfit.1
        have hmul : toNat (IndexInteger.uget s i.val.toUSize hi) * width < USize.size := by
          have := Nat.mul_le_mul_right width (Nat.le_of_lt he)
          have := hfit.2.1
          omega
        have e2 : (toUSize (IndexInteger.uget s i.val.toUSize hi) * width.toUSize).toNat =
            toNat (IndexInteger.uget s i.val.toUSize hi) * width := by
          rw [USize.toNat_mul_of_lt _ _ (by rw [e1, hw]; exact hmul), e1, hw]
        ⟨toUSize (IndexInteger.uget s i.val.toUSize hi) * width.toUSize, by
          rw [e2, hsrc]; exact Nat.mul_add_le_mul_of_lt _ he⟩)
      (fun b j =>
        have hj : j.val.toUSize.toNat = j.val :=
          USize.toNat_toUSize_of_lt _ (Nat.lt_trans j.2 hfit.1)
        have hsz : ArrayType.size src < USize.size := by rw [hsrc]; exact hfit.2.1
        have hbj : (b.1 + j.val.toUSize).toNat = b.1.toNat + j.val := by
          rw [USize.toNat_add_of_lt_size (by rw [hj]; have := b.2; have := j.2; omega), hj]
        ArrayType.uget src (b.1 + j.val.toUSize) (by have := b.2; have := j.2; omega))
  else none

end Tensor.Internal

end NumLean
