/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Compressed

/-!
# The compressed layout read as sparse vectors: lemmas

The theorems about `Sparse/Compressed.lean`, in `CompressedPattern.Lemmas` and `CompressedLayout.Lemmas`. The side
conditions of the definitions and the `@[csimp]` lemmas stay in that file; the long proofs are in
`Sparse/Internal/Compressed/`.

* `toLinear`: `nnz_toLinear`, `getElem_toLinear` (the stored position `k` is at
  `indices.table[k] + nInner * pointers.segmentOf k`), `findSorted_toLinear` (the search of the linear position is the
  search in the segment), and so `CompressedLayout.Lemmas.get_eq_getElem_toLinear`: the entry of the layout at
  `(o, n)` is the entry of the sparse vector of its linear pattern and its values.
* `ofLinear`: `nnz_ofLinear`, `getElem_indices_ofLinear`, `outer_ofLinear` (the segment `pointers.segmentOf k`), the
  round trip `toLinear_ofLinear` (`getElem_toLinear_ofLinear`, `indices_toLinear_ofLinear`), and
  `CompressedLayout.Lemmas.get_ofLinear`: the layout of a sparse vector has its entries.
* `segmentPattern`, `segment`: `getElem_segmentPattern_indices`, `getElem_segmentValues`, `getElem_segment` (the
  entry of the segment `o` at `j` is `L.get o (toFin j)`).
* `nnz_compressByInner`, `get_compressByInner`: `compressByInner` keeps the number of stored entries, and
  `(compressByInner L).get n o = L.get o n`, exact for every `X`.
-/

@[expose] public section

namespace NumLean

universe u v

namespace CompressedPattern.Lemmas

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

theorem nnz_toLinear : p.toLinear.nnz = p.nnz := rfl

theorem getElem_toLinear (k : Fin p.nnz) :
    p.toLinear.indices.table[k.1]'k.2 = p.indices.table[k] + nInner * (p.pointers.segmentOf k).1 := by
  change (Internal.linearIndices p)[k] = _
  rw [Internal.getElem_linearIndices, Nat.mul_comm, Nat.add_comm]

/-- The search of the linear position `n + nInner * o` among all stored positions is the search of
`n` in the segment `o`. -/
theorem findSorted_toLinear (o : Fin nOuter) (n : Fin nInner) :
    p.toLinear.indices.table.findSorted 0 p.nnz (n.1 + nInner * o.1) = p.find o n.1 :=
  Internal.findSorted_linearIndices p o n

section OfLinear

variable (q : SparseVector.Pattern (nOuter * nInner))

theorem nnz_ofLinear : (ofLinear q).nnz = q.nnz := rfl

theorem getElem_indices_ofLinear (k : Fin (ofLinear q).nnz) :
    (ofLinear q).indices.table[k] = q.indices.table[k.1]'k.2 % nInner :=
  Internal.getElem_indices_ofLinear q k

/-- The segment of a stored position of `ofLinear q` is the quotient of its linear position. -/
theorem outer_ofLinear (k : Fin (ofLinear q).nnz) :
    ((ofLinear q).pointers.segmentOf k).1 = q.indices.table[k.1]'k.2 / nInner :=
  Internal.outer_ofLinear q k

/-- The linear positions of `ofLinear q` are those of `q`. -/
theorem getElem_toLinear_ofLinear (k : Fin (ofLinear q).nnz) :
    (ofLinear q).toLinear.indices.table[k.1]'k.2 = q.indices.table[k.1]'k.2 :=
  Internal.getElem_linearIndices_ofLinear q k

theorem indices_toLinear_ofLinear :
    ((ofLinear q).toLinear.indices.table : IndexArray q.nnz) = q.indices.table :=
  IndexArray.Lemmas.ext fun k => getElem_toLinear_ofLinear q k

/-- `toLinear` undoes `ofLinear`. -/
theorem toLinear_ofLinear : (ofLinear q).toLinear = q :=
  SparseVector.Lemmas.Pattern.ext_of_mem fun _ =>
    ⟨fun ⟨k, hk⟩ => ⟨k, (getElem_toLinear_ofLinear q k).symm.trans hk⟩,
      fun ⟨k, hk⟩ => ⟨k, (getElem_toLinear_ofLinear q k).trans hk⟩⟩

end OfLinear

/-- The stored indices of the segment `o` are those of `indices` from `pointers.start o` on. -/
@[simp] theorem getElem_segmentPattern_indices (o : Fin nOuter) (k : Fin (p.pointers.segmentLength o)) :
    (p.segmentPattern o).indices.table[k.1]'k.2 = p.indices.table[(⟨p.pointers.start o + k.1, by
      have := Tensor.Lemmas.Offsets.start_add_segmentLength_le p.pointers o; omega⟩ : Fin p.nnz)] :=
  Tensor.Lemmas.Offsets.getElem_segment p.pointers p.indices.table o k

end CompressedPattern.Lemmas

namespace CompressedLayout.Lemmas

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The entry of the layout at `(o, n)` is the entry at `(o, n)` of the sparse vector over
`Fin nOuter × Fin nInner` with the linear pattern and the same values. -/
theorem get_eq_getElem_toLinear [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner) :
    L.get o n =
      (⟨L.pattern.toLinear, L.values⟩ : SparseVector X (Fin nOuter × Fin nInner))[(o, n)] := by
  rw [SparseVector.Lemmas.getElem_eq_get, SparseVector.Internal.get_eq_entry, CompressedLayout.Lemmas.get_eq_entry]
  exact congrArg _ (CompressedPattern.Lemmas.findSorted_toLinear L.pattern o n).symm

/-- The entry of `ofLinear q values` at `(o, n)` is the entry of the sparse vector `⟨q, values⟩` at
`(o, n)`, the linear position `n + nInner * o`. -/
theorem get_ofLinear [Zero X] (q : SparseVector.Pattern (nOuter * nInner))
    (values : X^[q.nnz]) (o : Fin nOuter) (n : Fin nInner) :
    (ofLinear q values).get o n =
      (⟨q, values⟩ : SparseVector X (Fin nOuter × Fin nInner))[(o, n)] :=
  Internal.get_ofLinear q values o n

variable {a b : Nat}

/-- The entries of `compressByInner L` are those of `L` with the outer and inner index exchanged:
exact for every `X`, since the values are moved and never added. -/
theorem get_compressByInner [Zero X] (L : CompressedLayout X a b) (o : Fin a) (n : Fin b) :
    L.compressByInner.get n o = L.get o n := by
  rw [Lemmas.compressByInner_eq_impl, compressByInnerImpl, Internal.compressByInner_eq]
  exact Internal.get_compressByInnerFormula L o n

/-- Compressing by the inner index keeps the number of stored entries: the position `outer + a * inner` of the
stored entry `k` is found by the search at its outer and inner index, and a position that the search finds comes from
one stored entry. -/
theorem nnz_compressByInner [Zero X] (L : CompressedLayout X a b) :
    L.compressByInner.pattern.nnz = L.pattern.nnz := by
  have h : L.compressByInner.pattern.nnz =
      (Finset.univ.filter fun r : Fin (b * a) => (L.pattern.find r.modNat r.divNat.1).isSome = true).card :=
    by unfold compressByInner; exact SparseVector.Lemmas.Pattern.nnz_filter _
  rw [h]
  have key : ∀ (r : Fin (b * a)) (k : Fin L.pattern.nnz), L.pattern.find r.modNat r.divNat.1 = some k ↔
      L.pattern.pointers.segmentOf k = r.modNat ∧ L.pattern.indices.table[k] = r.divNat.1 := fun r k => by
    rw [CompressedPattern.Lemmas.find_eq_some_iff, Tensor.Lemmas.Offsets.segmentOf_eq_iff, and_assoc]
  have := Finset.card_bij
    (s := Finset.univ.filter fun r : Fin (b * a) => (L.pattern.find r.modNat r.divNat.1).isSome = true)
    (t := (Finset.univ : Finset (Fin L.pattern.nnz)))
    (fun r hr => (L.pattern.find r.modNat r.divNat.1).get (Finset.mem_filter.1 hr).2)
    (fun _ _ => Finset.mem_univ _)
    (fun r hr r' hr' e => by
      have e1 := (key r _).1 (Option.some_get (Finset.mem_filter.1 hr).2).symm
      have e2 := (key r' _).1 (Option.some_get (Finset.mem_filter.1 hr').2).symm
      rw [← e] at e2
      exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (e1.2.symm.trans e2.2)) (e1.1.symm.trans e2.1)))
    (fun k _ => by
      let r : Fin (b * a) := finProdFinEquiv (⟨L.pattern.indices.table[k], L.pattern.indices.bounded k⟩, L.pattern.pointers.segmentOf k)
      have hr : finProdFinEquiv.symm r = (⟨L.pattern.indices.table[k], L.pattern.indices.bounded k⟩, L.pattern.pointers.segmentOf k) :=
        finProdFinEquiv.symm_apply_apply _
      have hd : r.divNat = ⟨L.pattern.indices.table[k], L.pattern.indices.bounded k⟩ := congrArg Prod.fst hr
      have hm : r.modNat = L.pattern.pointers.segmentOf k := congrArg Prod.snd hr
      have hf : L.pattern.find r.modNat r.divNat.1 = some k :=
        (key r k).2 ⟨hm.symm, by rw [hd]⟩
      refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hf]; rfl⟩, ?_⟩
      simp only [hf, Option.get_some])
  simpa using this

variable [HasDefaultFlatRepr K Ks] {J : Type v} [IndexType J nInner]

/-- The values of the segment `o` are those of `L.values` from `pointers.start o` on. -/
theorem getElem_segmentValues [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (k : Fin (L.pattern.pointers.segmentLength o)) :
    (L.segment o : SparseVector X J).values[k.1]'k.2 = L.values[(⟨L.pattern.pointers.start o + k.1, by
      have := Tensor.Lemmas.Offsets.start_add_segmentLength_le L.pattern.pointers o; omega⟩ : Fin L.pattern.nnz)] :=
  Internal.getElem_segmentValues L o k

/-- The entry of the segment `o` at `j` is the entry of the layout at `(o, toFin j)`. -/
theorem getElem_segment [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (j : J) :
    (L.segment o : SparseVector X J)[j] = L.get o (toFin j) := by
  rw [CompressedLayout.Lemmas.get_eq_entry, SparseVector.Lemmas.getElem_eq_get, SparseVector.Internal.get_eq_entry]
  exact Internal.entry_segment L o (toFin j).1

end CompressedLayout.Lemmas

end NumLean
