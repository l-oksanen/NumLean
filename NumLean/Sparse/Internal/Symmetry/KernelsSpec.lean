/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.Symmetry.Kernels
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.Internal.Flat

/-!
# What the mirrored-entry fold computes

On the stores of the pointers and of the indices of a square layout `L` (linked by `hlp` and `hlx`), a
result of `mirrorFoldKernel` with the values of `L` is
`L.foldStored init fun acc o j v => f acc v (L.get j o)` (`mirrorFoldKernel_eq`): the fold over the stored
entries, segment by segment and in stored order, of the stored value with the entry across the
diagonal. The statement is exact for every `Y` and every `f`, with no laws.

The proof is the walk theorem `segmentWalk_eq_foldl` (`Tensor/Internal/Offsets/Walk.lean`: the walk is
the fold over the segments of the fold of its step over the stored positions of the segment, the order of
`foldStored`) with the step `mirrorFoldStep` read at one stored position: its mirrored read at the answer `r`
of the search is `L.get j o` (`mirrorRead_eq`), `r` being the position that `L.pattern.find j o` finds, or `nnz`
(`Tensor.Offsets.Internal.toNat_searchSegment`). That a result `some y` has passed the size test is core's
`Option.dite_none_right_eq_some`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {n : Nat}

/-- The mirrored read: at the answer `r` of a search for the inner index `b` in the segment `a` (the
position that `L.pattern.find a b` finds, or `nnz = nx`), the value read if `r < nx`, and `0` otherwise,
is the entry `L.get a b`. -/
theorem mirrorRead_eq (L : CompressedLayout R n n) {nx : USize} (hnx : nx.toNat = L.pattern.nnz)
    (hnv : nx.toNat ≤ ArrayType.size L.values.data) (a b : Fin n) (r : USize)
    (hr : r.toNat = match L.pattern.find a b.1 with
      | some k => k.1
      | none => L.pattern.nnz) :
    (if h : r < nx then
        ArrayType.uget L.values.data r (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hnv)
      else 0) = L.get a b := by
  rcases hfind : L.pattern.find a b.1 with _ | k
  · rw [hfind] at hr
    simp only at hr
    have : ¬ r < nx := fun h => by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    simp only [this, ↓reduceDIte]
    rw [CompressedLayout.Lemmas.get_of_find_eq_none L a b hfind]
  · rw [hfind] at hr
    simp only at hr
    have hlt : r < nx := USize.lt_iff_toNat_lt.mpr (by rw [hr, hnx]; exact k.2)
    simp only [hlt, ↓reduceDIte]
    rw [CompressedLayout.Lemmas.get_of_find_eq_some L a b k hfind, ArrayType.uget_eq,
      Tensor.Lemmas.getElem_eq_get_data L.values k (by rw [L.values.size_data, Nat.mul_one]; exact k.2)]
    exact ArrayType.get_congr _ hr _ _

/-- **The mirrored-entry fold.** On the stores `sp` of the pointers and `sx` of the indices of the
square layout `L` (linked by `hlp` and `hlx`), a result of `mirrorFoldKernel` with the values of `L` is
the fold over the stored entries, segment by segment and in stored order, of `f acc v (L.get j o)`: the
stored value `v` at `(o, j)` with the entry at `(j, o)`. Exact for every `Y` and every `f`. `hb` is any
proof (at the dispatch, `IndexArray.Internal.toNat_uget_lt_of_entry_lt hlx L.pattern.indices.bounded`). -/
theorem mirrorFoldKernel_eq {Y : Type} (L : CompressedLayout R n n) {sp : Store ι}
    {hp : size sp = n + 1} {sx : Store κ} {hx : size sx = L.pattern.nnz}
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < n) (init : Y)
    (f : Y → R → R → Y) {y : Y} (hy : mirrorFoldKernel sp hp sx hx hb L.values init f = some y) :
    y = L.foldStored init fun acc o j v => f acc v (L.get j o) := by
  unfold mirrorFoldKernel at hy
  obtain ⟨hfit, hy⟩ := Option.dite_none_right_eq_some.mp hy
  obtain rfl := Option.some.inj hy
  have hno : n.toUSize.toNat = n := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2
  have hvals : ArrayType.size L.values.data = L.pattern.nnz := by rw [L.values.size_data, Nat.mul_one]
  have hnn : n < USize.size := by have := hfit.1; omega
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < n :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hnn)]; exact hb k hk
  rw [segmentWalk_eq_foldl L.pattern.pointers L.pattern.indices sp hp sx hx hlp hlx hb' (fun o _ => o)
    (mirrorFoldStep sp hp sx L.values.data hvals L.pattern.nnz.toUSize hnx (by rw [hnx, hx]) f)
    hno hnx hnn init]
  unfold foldStored foldSegment
  congr 1
  funext acc o
  congr 1
  funext acc k
  -- the step at the stored position `k`: `f acc v (L.get j o)`
  set j := L.pattern.indices.get k with hj
  have hlt : k.1.toUSize.toNat = k.1 :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size))
  -- the segment of `L.pattern.find` is the segment of its pointers
  have hs := toNat_searchSegment L.pattern.pointers L.pattern.indices hlp hlx hfit.1 hnn hnx j o
  rw [show L.pattern.indices.table.findSorted (L.pattern.pointers.start j) (L.pattern.pointers.finish j) o.1 =
    L.pattern.find j o.1 from rfl] at hs
  simp only [mirrorFoldStep]
  congr 1
  · rw [ArrayType.uget_eq, Tensor.Lemmas.getElem_eq_get_data L.values k
      (by rw [L.values.size_data, Nat.mul_one]; exact k.2)]
    exact ArrayType.get_congr _ hlt _ _
  · refine mirrorRead_eq L hnx (by rw [hnx, hvals]) j o _ ?_
    rw [hs]
    cases L.pattern.find j o.1 <;> rfl

end CompressedLayout.Internal

end NumLean
