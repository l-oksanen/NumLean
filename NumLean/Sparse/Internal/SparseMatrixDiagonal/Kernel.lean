module

public import NumLean.Tensor.Internal.Compressed.SearchSegment

/-!
# The diagonal of a square compressed layout: the kernel

The entry `o` of the diagonal of a compressed layout `L` with `n` segments over `n` inner indices is
`L.get o o`, the stored value of the inner index `o` in the segment `o`, or `0` (`diagonalFormula`, the
meaning, the cold formula of the dispatch). The kernel `diagonalKernel` is shaped like
`Tensor.Internal.gatherAtKernel`: one `ArrayType.ofFnBlocks n nX`, with no loop state. The block `o` is
one search for `o` in the segment `o` (`CompressedPattern.Internal.searchSegment`), whose answer `r` (the
stored position, or the sentinel `nnz`) gives the block base `r * nX` in the values. The component `j`
is the value component at `r * nX + j` when the base is below `nnz * nX` (the index is stored), and
the component `j` of `0` otherwise. The base carries the proof that a base below `nnz * nX` starts a
whole block of the values, so no read is checked and nothing panics. The kernel returns `none` unless
the sizes fit a `USize` (`DiagonalFit`), and the caller then runs the formula. The specification is
`Internal/SparseMatrixDiagonal/KernelSpec.lean`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X]

/-- The diagonal of a square compressed layout: entry `o` is `L.get o o`. The meaning of
`diagonalKernel`, and the cold formula of its dispatch. -/
@[noinline] def diagonalFormula {n : Nat} (L : CompressedLayout X n n) : Tensor X (Fin n) :=
  Tensor.ofFn fun o => L.get o o

/-- The sizes of the diagonal kernel fit a `USize`: the `n + 1` pointers, the `nnz` stored entries, the
width `nX` of a value, and the components of the output and of the values. -/
def DiagonalFit (n nnz nX : Nat) : Prop :=
  n + 1 < USize.size ∧ nnz < USize.size ∧ nX < USize.size ∧ n * nX < USize.size ∧
    nnz * nX < USize.size

instance (n nnz nX : Nat) : Decidable (DiagonalFit n nnz nX) := by
  unfold DiagonalFit; infer_instance

/-- The block base `r * w` of a position `r ≤ m` is exact when `m * w` fits a `USize`. -/
theorem toNat_mul_toUSize_of_le {m w : Nat} (hw : w < USize.size) (hm : m * w < USize.size)
    (r : USize) (hr : r.toNat ≤ m) : (r * w.toUSize).toNat = r.toNat * w := by
  have hww : w.toUSize.toNat = w := USize.toNat_toUSize_of_lt _ hw
  have : r.toNat * w ≤ m * w := Nat.mul_le_mul_right w hr
  rw [USize.toNat_mul_of_lt _ _ (by rw [hww]; omega), hww]

/-- A block base `r * w` of a position `r ≤ m` that is below `m * w` starts a whole block of `m` blocks
of width `w`. -/
theorem toNat_mul_toUSize_add_le {m w : Nat} (hw : w < USize.size) (hm : m * w < USize.size)
    (r : USize) (hr : r.toNat ≤ m) (h : r * w.toUSize < (m * w).toUSize) :
    (r * w.toUSize).toNat + w ≤ m * w := by
  have e := toNat_mul_toUSize_of_le hw hm r hr
  have h' := USize.lt_iff_toNat_lt.mp h
  rw [e, USize.toNat_toUSize_of_lt _ hm] at h'
  rw [e]
  exact Nat.mul_add_le_mul_of_lt w (Nat.lt_of_mul_lt_mul_right h')

/-- The diagonal of the square compressed layout with the pointers in the store `sp`, the indices in
the store `sx` and the stored values `vals`: entry `o` is the value stored at the inner index `o` of the
segment `o`, or `0`. One search per segment (`searchSegment`), then the components of the value moved
block by block (`ArrayType.ofFnBlocks`). `none` if a size does not fit a `USize` (`DiagonalFit`). -/
@[specialize] def diagonalKernel {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {n nnz : Nat}
    (sp : Store ι) (hp : size sp = n + 1) (sx : Store κ) (hx : size sx = nnz)
    (vals : Tensor X (Fin nnz)) : Option (Tensor X (Fin n)) :=
  if hfit : DiagonalFit n nnz nX then
    have hnx : nnz.toUSize.toNat ≤ size sx := by rw [USize.toNat_toUSize_of_lt _ hfit.2.1, hx]
    have hsz : ArrayType.size vals.data = nnz * nX := vals.size_data
    -- the machine words of the sizes, computed once, outside the loops
    let nnzU := nnz.toUSize
    let wU := nX.toUSize
    let endU := (nnz * nX).toUSize
    some
      { data := ArrayType.ofFnBlocks n nX
          (α := { b : USize // b < endU → b.toNat + nX ≤ ArrayType.size vals.data })
          (fun o =>
            let r := searchSegment sp sx nnzU hnx o.1.toUSize
              (toNat_toUSize_add_one_lt_size hp hfit.1 o) o.1.toUSize
            have hr : r.toNat ≤ nnz := by
              have := toNat_searchSegment_le sp sx nnzU hnx o.1.toUSize
                (toNat_toUSize_add_one_lt_size hp hfit.1 o) o.1.toUSize
              rwa [USize.toNat_toUSize_of_lt _ hfit.2.1] at this
            ⟨r * wU, fun h => by
              rw [hsz]; exact toNat_mul_toUSize_add_le hfit.2.2.1 hfit.2.2.2.2 r hr h⟩)
          (fun b j =>
            if hb : b.1 < endU then
              have hj : j.1.toUSize.toNat = j.1 := USize.toNat_toUSize_of_lt _ (Nat.lt_trans j.2 hfit.2.2.1)
              have h1 := b.2 hb
              have hlt : nnz * nX < USize.size := hfit.2.2.2.2
              ArrayType.uget vals.data (b.1 + j.1.toUSize) (by
                rw [USize.toNat_add_of_lt_size (by rw [hj]; have := j.2; omega), hj]
                have := j.2; omega)
            else HasFlatRepr.getComp (Ks := Ks) (0 : X) j.1 j.2)
        size_data := (ArrayType.size_eq _).trans (ArrayType.toArray_ofFnBlocks_size n nX _ _) }
  else none

end CompressedLayout.Internal

end NumLean
