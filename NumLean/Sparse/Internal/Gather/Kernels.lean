module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Sparse.Internal.IndexArray.IndexInteger
public import NumLean.Sparse.Internal.IndexArray.Raw

/-!
# `Tensor.gatherAt`: the gather kernel

The kernel of `Tensor.gatherAt` (`NumLean/Sparse/Gather.lean`) over `[IndexInteger ι]`, one kernel for the
three storages of the indices (`UInt32`, `UInt64`, `Nat`; the dispatch is `Internal/Gather/GatherAt.lean`,
the spec `Internal/Gather/Spec.lean`). It is built like NumLean's
`copyGatherImpl`: one `ArrayType.ofFnBlocks`, the block `k` starting at `idx[k] * nX` and its components
read with `uget`. The base of a block carries the proof that the block is in range, so no read is
unchecked without a reason: the entries of the index store are below `n` (`hb`), and the size test made
once before the loop says that no product wraps. The kernel returns `none` where the test fails, and
the caller runs the formula.
-/

@[expose] public section

namespace NumLean

namespace Gather.Internal

open IndexInteger IndexArray.Internal

universe u v

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {ι : Type} [IndexInteger ι] {m n : Nat}

/-- The tensor whose entry `k` is `xs[idx[k]]`, for the entries of the store `s` of the indices. `hb`:
every entry of `s` is below `n`. `none` if a size or a product does not fit a `USize`. -/
@[specialize] def gatherKernel (s : Store ι) (hs : size s = m) (xs : Tensor X (Fin n))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < n) :
    Option (Tensor X (Fin m)) :=
  if hfit : nX < USize.size ∧ n * nX < USize.size ∧ m < USize.size ∧ n < USize.size then
    some
      { data := ArrayType.ofFnBlocks m nX
          (α := { b : USize // b.toNat + nX ≤ ArrayType.size xs.data })
          (fun i =>
            have hi : i.val.toUSize.toNat < size s := by
              rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans i.2 hfit.2.2.1)]; omega
            have he := hb i.val.toUSize hi
            have e1 : (toUSize (uget s i.val.toUSize hi)).toNat = toNat (uget s i.val.toUSize hi) :=
              toNat_toUSize _ (by omega)
            have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
            have hmul : toNat (uget s i.val.toUSize hi) * nX < USize.size := by
              have := Nat.mul_le_mul_right nX (Nat.le_of_lt he); omega
            have e2 : (toUSize (uget s i.val.toUSize hi) * nX.toUSize).toNat =
                toNat (uget s i.val.toUSize hi) * nX := by
              rw [USize.toNat_mul_of_lt _ _ (by rw [e1, hw]; exact hmul), e1, hw]
            ⟨toUSize (uget s i.val.toUSize hi) * nX.toUSize, by
              rw [e2, xs.size_data]; exact Nat.mul_add_le_mul_of_lt _ he⟩)
          (fun b j =>
            have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
            have hj : j.val.toUSize.toNat = j.val :=
              USize.toNat_toUSize_of_lt _ (Nat.lt_trans j.2 hfit.1)
            have hsz : ArrayType.size xs.data < USize.size := by rw [xs.size_data]; exact hfit.2.1
            have hbj : (b.1 + j.val.toUSize).toNat = b.1.toNat + j.val :=
              by rw [USize.toNat_add_of_lt_size (by rw [hj]; have := b.2; have := j.2; omega), hj]
            ArrayType.uget xs.data (b.1 + j.val.toUSize) (by have := b.2; have := j.2; omega))
        size_data := (ArrayType.size_eq _).trans (ArrayType.toArray_ofFnBlocks_size m nX _ _) }
  else none

end Gather.Internal

end NumLean
