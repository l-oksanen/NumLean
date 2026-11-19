module

public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernels
public import NumLean.Tensor.Internal.Compressed.SegmentLoop
public import NumLean.Sparse.Internal.SparseVector.ScatterSpec

/-!
# The component laws of the block step

The block steps of the block kernels (`Kernels.lean`, `ScatterKernels.lean`), built from the reads and writes
at a `USize` offset of NumLean (`SmallTensor.ureadFlat` and `SmallTensor.uwriteFlat`, with the laws
`SmallTensor.getElem_ureadFlat` and `SmallTensor.get_uwriteFlat` of `SmallTensor/Internal/HasFlatReprLemmas.lean`):

* `get_blockStep`, `get_blockScatterStep`: the block `o` (resp. `j`) of the output becomes
  `acc + v.matVecMul xb` (resp. `acc + (SmallTensor.transpose v).matVecMul xo`), with `acc`, `v` and `xb` the
  blocks read, and every other position is unchanged.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

section Steps

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [Zero R] [Add R] [Mul R]

/-- **The law of the row block step.** Position `q` of the output after the step at `(k, j, o)` is, in
the block `o` (`o * m ≤ q < o * m + m`), component `q - o * m` of `acc + v.matVecMul xb`, with `acc` the
block `o` of the output, `v` the stored block `k` and `xb` the block `j` of `x`, all read before the
write; every other position is unchanged. -/
theorem get_blockStep (m n : Nat) {nOuter nInner nnz : Nat} (vals xs : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) (hxs : ArrayType.size xs = nInner * n)
    (hfit : BlockProductFit nOuter nInner nnz m n) (k j o : USize) (hk : k.toNat < nnz)
    (hj : j.toNat < nInner) (ho : o.toNat < nOuter) (out : Ks) (hout : ArrayType.size out = nOuter * m)
    (q : Nat) (hq : q < nOuter * m) :
    ArrayType.get (blockStep m n vals xs hvals hxs hfit k j o hk hj ho out hout).1 q
        (by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nOuter * m)]; exact hq) =
      if hb : o.toNat * m ≤ q ∧ q < o.toNat * m + m then
        ((SmallTensor.ureadFlat out (o * m.toUSize)
            (by rw [hout]; exact (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).2)
            (by rw [hout]; exact hfit.2.2.2.1) : SmallTensor R h(m)) +
          (SmallTensor.ureadFlat vals (k * (m * n).toUSize)
            (by
              rw [hvals]
              exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
            (by rw [hvals]; exact hfit.2.2.2.2.2) : SmallTensor R h(m, n)).matVecMul
            (SmallTensor.ureadFlat xs (j * n.toUSize)
              (by rw [hxs]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2)
              (by rw [hxs]; exact hfit.2.2.2.2.1) : SmallTensor R h(n)))[(⟨q - o.toNat * m, by omega⟩ : Fin m)]
      else ArrayType.get out q (by rw [hout]; exact hq) := by
  have hbe := (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).1
  simp only [blockStep]
  rw [SmallTensor.get_uwriteFlat _ _ _ _ _ q (by rw [hout]; exact hq)]
  by_cases hb : o.toNat * m ≤ q ∧ q < o.toNat * m + m
  · rw [dite_eq_left (by rw [hbe]; exact hb), dite_eq_left hb]
    congr 1
    exact Fin.ext (by simp only [hbe])
  · rw [dite_eq_right (by rw [hbe]; exact hb), dite_eq_right hb]

/-- **The law of the scatter block step.** Position `q` of the output after the step at `(k, j)` with the
block `xo` of `x` is, in the block `j` (`j * n ≤ q < j * n + n`), component `q - j * n` of
`acc + (SmallTensor.transpose v).matVecMul xo`, with `acc` the block `j` of the output and `v` the stored
block `k`, both read before the write; every other position is unchanged. -/
theorem get_blockScatterStep (m n : Nat) {nOuter nInner nnz : Nat} (vals : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) (hfit : BlockProductFit nOuter nInner nnz m n)
    (k j : USize) (hk : k.toNat < nnz) (hj : j.toNat < nInner) (xo : SmallTensor R h(m)) (out : Ks)
    (hout : ArrayType.size out = nInner * n) (q : Nat) (hq : q < nInner * n) :
    ArrayType.get (blockScatterStep m n vals hvals hfit k j hk hj xo out hout).1 q
        (by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nInner * n)]; exact hq) =
      if hb : j.toNat * n ≤ q ∧ q < j.toNat * n + n then
        ((SmallTensor.ureadFlat out (j * n.toUSize)
            (by rw [hout]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2)
            (by rw [hout]; exact hfit.2.2.2.2.1) : SmallTensor R h(n)) +
          (SmallTensor.transpose (SmallTensor.ureadFlat vals (k * (m * n).toUSize)
            (by
              rw [hvals]
              exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
            (by rw [hvals]; exact hfit.2.2.2.2.2) : SmallTensor R h(m, n))).matVecMul xo)[
            (⟨q - j.toNat * n, by omega⟩ : Fin n)]
      else ArrayType.get out q (by rw [hout]; exact hq) := by
  have hbe := (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).1
  simp only [blockScatterStep]
  rw [SmallTensor.get_uwriteFlat _ _ _ _ _ q (by rw [hout]; exact hq)]
  by_cases hb : j.toNat * n ≤ q ∧ q < j.toNat * n + n
  · rw [dite_eq_left (by rw [hbe]; exact hb), dite_eq_left hb]
    congr 1
    exact Fin.ext (by simp only [hbe])
  · rw [dite_eq_right (by rw [hbe]; exact hb), dite_eq_right hb]

end Steps

end CompressedLayout.Internal

end NumLean
