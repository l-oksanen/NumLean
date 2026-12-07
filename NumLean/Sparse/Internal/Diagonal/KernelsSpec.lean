/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.Diagonal.Kernels
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Storage.IndexIntegerLemmas

/-!
# What `CompressedLayout.Internal.diagonalKernel` computes

On stores linked to the pattern of a square layout `L` (`hlp`, `hlx`), entry `o` of a result of
`diagonalKernel` is `L.get o o` (`getElem_diagonalKernel`), for every entry type `X`: the values are moved,
not computed. The proof is that of `Tensor.Internal.getElem_gatherTensor`: the entries agree component by
component (`HasFlatRepr.ext`), component `j` of block `o` is the component function at the block value
(`ArrayType.get_ofFnBlocks`), and the block value is `r * nX` for the answer `r` of the search, which is
the position that `L.pattern.find o o` finds, or `nnz` (`Tensor.Offsets.Internal.toNat_searchSegment`). A found position `k` gives
the base `k * nX < nnz * nX` and the component `j` of `L.values[k]`; no position gives the base
`nnz * nX` and the component `j` of `0`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- A result of `diagonalKernel` has passed the size test (`DiagonalFit`). -/
theorem fit_of_diagonalKernel_eq_some {n nnz : Nat} (sp : Store ι) (hp : size sp = n + 1)
    (sx : Store κ) (hx : size sx = nnz) (vals : Tensor X (Fin nnz)) {d : Tensor X (Fin n)}
    (hd : diagonalKernel sp hp sx hx vals = some d) : DiagonalFit n nnz nX := by
  unfold diagonalKernel at hd
  split at hd
  · assumption
  · cases hd

/-- **The diagonal kernel.** On stores linked to the pattern of the square layout `L` (`hlp`, `hlx`),
entry `o` of a result of `diagonalKernel` is the entry `L.get o o` of the layout. -/
theorem getElem_diagonalKernel {n : Nat} (L : CompressedLayout X n n) {sp : Store ι}
    {hp : size sp = n + 1} {sx : Store κ} {hx : size sx = L.pattern.nnz}
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table)
    {d : Tensor X (Fin n)} (hd : diagonalKernel sp hp sx hx L.values = some d) (o : Fin n) :
    d[o] = L.get o o := by
  have hfit := fit_of_diagonalKernel_eq_some sp hp sx hx L.values hd
  unfold diagonalKernel at hd
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at hd
  obtain rfl := Option.some.inj hd
  obtain ⟨h1, hnnz, hw, -, hm⟩ := hfit
  apply HasFlatRepr.ext (Ks := Ks)
  intro j hj
  rw [Tensor.Lemmas.getComp_getElem_eq_get]
  refine (ArrayType.get_ofFnBlocks (Ks := Ks) n nX _ _ o ⟨j, hj⟩ _).trans ?_
  dsimp only
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hnnz
  -- the segment of `L.pattern.find` is the segment of its pointers
  have hs := toNat_searchSegment L.pattern.pointers L.pattern.indices hlp hlx h1 (by omega) hnx o o
  rw [show L.pattern.indices.table.findSorted (L.pattern.pointers.start o) (L.pattern.pointers.finish o) o.1 =
    L.pattern.find o o.1 from rfl] at hs
  have hle := Nat.le_trans (toNat_searchSegment_le sp sx L.pattern.nnz.toUSize (hnx.trans hx.symm).le
    o.1.toUSize (toNat_toUSize_add_one_lt_size hp h1 o) o.1.toUSize) (Nat.le_of_eq hnx)
  have hmul := USize.toNat_mul_toUSize_of_le hw hm _ hle
  have hend : (L.pattern.nnz * nX).toUSize.toNat = L.pattern.nnz * nX := USize.toNat_toUSize_of_lt _ hm
  have hj' : j.toUSize.toNat = j := USize.toNat_toUSize_of_lt _ (Nat.lt_trans hj hw)
  split
  · rename_i hb
    have hb' := USize.lt_iff_toNat_lt.mp hb
    rw [hmul, hend] at hb'
    rcases hfind : L.pattern.find o o.1 with _ | k
    · rw [hfind] at hs
      rw [hs] at hb'
      exact absurd hb' (Nat.lt_irrefl _)
    · rw [hfind] at hs
      simp only at hs
      rw [CompressedLayout.Lemmas.get_of_find_eq_some L o o k hfind, Tensor.Lemmas.getComp_getElem_eq_get, ArrayType.uget_eq]
      refine ArrayType.get_congr _ ?_ _ _
      have : k.1 * nX + nX ≤ L.pattern.nnz * nX := Nat.mul_add_le_mul_of_lt nX k.2
      rw [hs] at hmul
      rw [USize.toNat_add_of_lt_size (by rw [hmul, hj']; omega), hmul, hj']
      rfl
  · rename_i hb
    have hb' : ¬ _ := fun h => hb (USize.lt_iff_toNat_lt.mpr h)
    rw [hmul, hend] at hb'
    rcases hfind : L.pattern.find o o.1 with _ | k
    · rw [CompressedLayout.Lemmas.get_of_find_eq_none L o o hfind]
    · rw [hfind] at hs
      simp only at hs
      rw [hs] at hb'
      exact absurd (Nat.mul_lt_mul_of_pos_right k.2 (by omega)) hb'

end CompressedLayout.Internal

end NumLean
