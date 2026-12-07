/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Storage.Internal.Scatter

/-!
# `SparseVector.add`: the merge kernel

The body of `SparseVector.add` (`NumLean/Sparse/SparseVector.lean`) at run time, on the stores of the two
index arrays and the flat data of the two value tensors, so that it does not mention `SparseVector`. One
two-pointer pass over both index arrays pushes the union positions and the merged values together:

* a position stored on one side only is pushed with its `nX` components, copied one by one;
* a position stored on both sides is pushed once, with `x[k] + y[l]`: `X`'s own `+` on the two entries
  read with `HasFlatRepr.uget` at the `USize` offsets `i * nX` and `j * nX`, as in the formula. (`SparseVector.add` takes `[Add X]` and no `Add K`,
  so the flat add on the components is not available to its body; where `X`'s `+` acts componentwise,
  as for scalars and pairs, it is the same thing.)

The kernel is written over the input entry types `ι`, `ι'` and the output entry type `κ`, and the
entries of both inputs are compared after `IndexInteger.cast` to `κ`: between two fixed widths no `Nat`
is formed. The caller chooses `κ` from the bound `nI` and dispatches on the two storages
(`Internal/SparseVector/MergeDispatch.lean`); its specification is `Internal/SparseVector/MergeKernelsSpec.lean`. The values of a
one-sided position are appended by `ArrayType.Internal.pushBlock` (`Storage/Internal/Scatter.lean`).

The reads are unchecked; the sizes of the stores, of the value data and of the output (`p + q` entries at
most) are tested once against `USize.size` before the loop, and the kernel returns `none` (the caller runs
the formula) otherwise.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

open IndexInteger

universe u v

variable {Ks : Type u} {K : Type v} [ArrayType Ks K]

/-- The sizes that the merge loop forms as `USize`s fit: the two stores, their value data and the
width `nX`. -/
def MergeFit (nX p q : Nat) : Prop :=
  nX < USize.size ∧ p < USize.size ∧ q < USize.size ∧ p * nX < USize.size ∧ q * nX < USize.size

instance (nX p q : Nat) : Decidable (MergeFit nX p q) := by unfold MergeFit; infer_instance

variable {X : Type*} {nX : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [Add X]
  {ι ι' κ : Type} [IndexInteger ι] [IndexInteger ι'] [IndexInteger κ]

/-- The merge from the positions `i` of `sa` and `j` of `sb` on: push the smaller entry (cast to `κ`)
with its values, or, for equal entries, the entry once with the sum of the two values. `na`, `nb`
are the store sizes as `USize`s. -/
@[specialize] def mergeLoop (sa : Store ι) (sb : Store ι') (xv yv : Ks) (na nb : USize)
    (hna : na.toNat = size sa) (hnb : nb.toNat = size sb)
    (hxv : ArrayType.size xv = size sa * nX) (hyv : ArrayType.size yv = size sb * nX)
    (hfit : MergeFit nX (size sa) (size sb)) (i j : USize) (idx : Store κ) (vals : Ks)
    (hv : ArrayType.size vals = size idx * nX) :
    { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX } :=
  have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
  if hi : i < na then
    have hi' : i.toNat < size sa := hna ▸ USize.lt_iff_toNat_lt.mp hi
    have hi1 := USize.toNat_add_one_of_lt hi
    have ox : (i * nX.toUSize).toNat = i.toNat * nX ∧ i.toNat * nX + nX ≤ size sa * nX := by
      have h := USize.toNat_mul_toUSize_block i nX (size sa) hi' hfit.2.2.2.1; omega
    let a : κ := cast (uget sa i hi')
    if hj : j < nb then
      have hj' : j.toNat < size sb := hnb ▸ USize.lt_iff_toNat_lt.mp hj
      have hj1 := USize.toNat_add_one_of_lt hj
      have oy : (j * nX.toUSize).toNat = j.toNat * nX ∧ j.toNat * nX + nX ≤ size sb * nX := by
        have h := USize.toNat_mul_toUSize_block j nX (size sb) hj' hfit.2.2.2.2; omega
      let b : κ := cast (uget sb j hj')
      if a < b then
        let r := ArrayType.Internal.pushBlock xv (i * nX.toUSize) nX.toUSize (by rw [ox.1, hw, hxv]; exact ox.2)
          (by rw [hxv]; exact hfit.2.2.2.1) vals
        mergeLoop sa sb xv yv na nb hna hnb hxv hyv hfit (i + 1) j (push idx a) r.1
          (by rw [r.2, size_push, hv, hw, Nat.add_mul, Nat.one_mul])
      else if b < a then
        let r := ArrayType.Internal.pushBlock yv (j * nX.toUSize) nX.toUSize (by rw [oy.1, hw, hyv]; exact oy.2)
          (by rw [hyv]; exact hfit.2.2.2.2) vals
        mergeLoop sa sb xv yv na nb hna hnb hxv hyv hfit i (j + 1) (push idx b) r.1
          (by rw [r.2, size_push, hv, hw, Nat.add_mul, Nat.one_mul])
      else
        let e : X := HasFlatRepr.uget xv (i * nX.toUSize) (by rw [hxv, ox.1]; exact ox.2) +
          HasFlatRepr.uget yv (j * nX.toUSize) (by rw [hyv, oy.1]; exact oy.2)
        mergeLoop sa sb xv yv na nb hna hnb hxv hyv hfit (i + 1) (j + 1) (push idx a)
          (HasFlatRepr.push vals e)
          (by rw [HasFlatRepr.size_push, size_push, hv, Nat.add_mul, Nat.one_mul])
    else
      let r := ArrayType.Internal.pushBlock xv (i * nX.toUSize) nX.toUSize (by rw [ox.1, hw, hxv]; exact ox.2)
        (by rw [hxv]; exact hfit.2.2.2.1) vals
      mergeLoop sa sb xv yv na nb hna hnb hxv hyv hfit (i + 1) j (push idx a) r.1
        (by rw [r.2, size_push, hv, hw, Nat.add_mul, Nat.one_mul])
  else if hj : j < nb then
    have hj' : j.toNat < size sb := hnb ▸ USize.lt_iff_toNat_lt.mp hj
    have hj1 := USize.toNat_add_one_of_lt hj
    have oy : (j * nX.toUSize).toNat = j.toNat * nX ∧ j.toNat * nX + nX ≤ size sb * nX := by
      have h := USize.toNat_mul_toUSize_block j nX (size sb) hj' hfit.2.2.2.2; omega
    let r := ArrayType.Internal.pushBlock yv (j * nX.toUSize) nX.toUSize (by rw [oy.1, hw, hyv]; exact oy.2)
      (by rw [hyv]; exact hfit.2.2.2.2) vals
    mergeLoop sa sb xv yv na nb hna hnb hxv hyv hfit i (j + 1) (push idx (cast (uget sb j hj'))) r.1
      (by rw [r.2, size_push, hv, hw, Nat.add_mul, Nat.one_mul])
  else ⟨(idx, vals), hv⟩
termination_by (na.toNat - i.toNat) + (nb.toNat - j.toNat)
decreasing_by
  all_goals
    first
    | (have := USize.lt_iff_toNat_lt.mp hi; omega)
    | (have := USize.lt_iff_toNat_lt.mp hj; omega)

/-- The merge of the positions `sa` (values `xv`) and `sb` (values `yv`), the positions stored in the
entry type `κ`: one pass, each union position and its value pushed once; `none` when a size, or the
`p + q` positions that the output may hold, does not fit a `USize` (the caller then runs the formula).
The positions are exact when the entries fit `κ` and a `USize`. -/
@[specialize] def mergeKernel (κ : Type) [IndexInteger κ] {p q : Nat} (sa : Store ι)
    (ha : size sa = p) (sb : Store ι') (hb : size sb = q) (xv : Ks) (hxv : ArrayType.size xv = p * nX)
    (yv : Ks) (hyv : ArrayType.size yv = q * nX) : Option (Compacted Ks nX) :=
  if hfit : MergeFit nX p q ∧ p + q < USize.size then
    have hfit' : MergeFit nX (size sa) (size sb) := by rw [ha, hb]; exact hfit.1
    let r := mergeLoop (X := X) (κ := κ) sa sb xv yv (size sa).toUSize (size sb).toUSize
      (USize.toNat_toUSize_of_lt _ hfit'.2.1) (USize.toNat_toUSize_of_lt _ hfit'.2.2.1) (by rw [ha]; exact hxv)
      (by rw [hb]; exact hyv) hfit' 0 0 (emptyWithCapacity (p + q))
      (ArrayType.emptyWithCapacity ((p + q) * nX))
      (by rw [ArrayType.size_emptyWithCapacity, size_emptyWithCapacity, Nat.zero_mul])
    some ⟨size r.1.1, wrap r.1.1 rfl, r.1.2, r.2⟩
  else none

end SparseVector.Internal

end NumLean
