/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Basic
public import NumLean.Tensor.BasicLemmas
public import NumLean.Storage.HasFlatReprLemmas

/-!
# `Tensor.Internal.entry`: the entry found at a position

`entry v r` is the value `v[k]` at the position `k` that a search found (`r = some k`), and `0` if nothing was
found: `CompressedLayout.get` and `SparseVector.get` are this match (`CompressedLayout.Lemmas.get_eq_entry`,
`SparseVector.Internal.get_eq_entry`). An operation on the values gives the
operation on the entries when it fixes `0` (`entry_map`, `entry_add`).

`entryAt v nx r` is the same read at a `USize` answer of a search with a sentinel (`searchSegment`,
`searchSorted`): `HasFlatRepr.uget` at the `USize` offset `r * nX` if `r < nx`, `0` at the sentinel. It is
the value read of the run-time bodies of `A[i, j]` and `v[i]` (`entryAt_eq`).
-/

@[expose] public section

namespace NumLean

universe u

namespace Tensor.Internal

open NumLean.Tensor.Lemmas

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X]

variable {n : Nat} (v : Tensor X (Fin n) (Ks := Ks) (K := K) (nX := nX) (nI := n))

/-- The entry of `v` at a found position, `0` if nothing is found: `SparseVector.get` and `CompressedLayout.get` are this match. -/
def entry (r : Option (Fin n)) : X :=
  match r with
  | some k => v[k]
  | none => 0

/-- The entry found in values `w` that are `F` of the values `v`, for an `F` that fixes `0`. -/
theorem entry_map (r : Option (Fin n)) (w : Tensor X (Fin n) (Ks := Ks) (K := K) (nX := nX) (nI := n))
    (F : X → X) (hF : F 0 = 0) (hvw : ∀ k : Fin n, w[k] = F v[k]) :
    entry w r = F (entry v r) := by
  rcases r with _ | k
  · exact hF.symm
  · exact hvw k

/-- `entry_map` for a sum of two value tensors. -/
theorem entry_add [Add X] (r : Option (Fin n)) (v' w : Tensor X (Fin n) (Ks := Ks) (K := K) (nX := nX) (nI := n))
    (h0 : (0 : X) + 0 = 0) (hw : ∀ k : Fin n, w[k] = v[k] + v'[k]) :
    entry w r = entry v r + entry v' r := by
  rcases r with _ | k
  · exact h0.symm
  · exact hw k

/-- The value at the position `r` that a search with the sentinel `nx = n` answered (`hnx`), and `0` at the
sentinel: one `HasFlatRepr.uget` at the `USize` offset `r * nX`, no `Nat` arithmetic. `hfit`: the `n * nX`
scalars of the values fit a `USize`, so the offset is exact. -/
@[inline] def entryAt (nx : USize) (hnx : nx.toNat = n) (hfit : n * nX < USize.size) (r : USize) : X :=
  if hr : r < nx then
    have hrn : r.toNat < n := hnx ▸ USize.lt_iff_toNat_lt.mp hr
    have hw : nX < USize.size := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left nX (by omega)) hfit
    HasFlatRepr.uget v.data (r * HasFlatRepr.nXUSize X Ks) (by
      rw [HasFlatRepr.nXUSize_eq, USize.toNat_mul_toUSize_of_le hw hfit r (Nat.le_of_lt hrn),
        v.size_data]
      exact Nat.mul_add_le_mul_of_lt nX hrn)
  else 0

/-- `entryAt` is `entry` at the search result that `r` encodes: the position `k` for `some k`, the sentinel
`n` for `none`. -/
theorem entryAt_eq (nx : USize) (hnx : nx.toNat = n) (hfit : n * nX < USize.size) (r : USize)
    (o : Option (Fin n)) (hr : r.toNat = match o with | some k => k.1 | none => n) :
    entryAt v nx hnx hfit r = entry v o := by
  unfold entryAt entry
  rcases o with _ | k
  · have : ¬ r < nx := fun h => by have := USize.lt_iff_toNat_lt.mp h; simp only at hr; omega
    simp only [this, ↓reduceDIte]
  · simp only at hr
    have hlt : r < nx := USize.lt_iff_toNat_lt.mpr (by rw [hr, hnx]; exact k.2)
    have hw : nX < USize.size := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left nX (by have := k.2; omega)) hfit
    simp only [hlt, ↓reduceDIte, HasFlatRepr.uget_eq]
    rw [Tensor.Lemmas.getElem_eq_get, Tensor.get]
    apply HasFlatRepr.get_congr _ _ rfl
    rw [HasFlatRepr.nXUSize_eq, USize.toNat_mul_toUSize_of_le hw hfit r (by rw [hr]; exact Nat.le_of_lt k.2),
      hr]
    rfl

end Tensor.Internal

end NumLean
