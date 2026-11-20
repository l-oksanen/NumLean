module

public import NumLean.Sparse.Internal.Compressed.CompressByInnerFormula
public import NumLean.Sparse.Internal.Compressed.CompressByInnerSpec
public import NumLean.Tensor.IndirectLemmas
public import NumLean.Tensor.Internal.GatherAt.Spec
public import NumLean.Storage.Internal.IndexArray.Dispatch

/-!
# `CompressedLayout.compressByInner`: the same entries, compressed by the inner index

A layout with `a` segments over inner indices below `b` (the rows of a CSR matrix over its columns)
has the same entries as a layout with `b` segments over inner indices below `a` (the columns over the
rows): the conversion between CSR and CSC. Its meaning is the formula `Internal.compressByInnerFormula`
(`CompressByInnerFormula.lean`): the inner-major positions `outer + a * inner` of the stored entries in
increasing order, read as a linear pattern of the result, with the stored values moved and never added,
so the entries are equal for every `X` (`get_compressByInner`).

Its code is the template of `Storage/Internal/IndexArray/Dispatch.lean`: `Internal.compressByInner` is one
`withStorage` on the inner indices whose function is one call of `Internal.compressByInnerArray`, which runs
`Internal.compressByInnerKernel` on their store and falls back to the formula where it gives `none`. The
kernel is a counting sort by the inner index, composed of kernels:

1. the stable sort permutation of the inner indices, bound `b` (`Tensor.Internal.radixSortAt?`: one
   `bucket?` pass when `b ≤ max (2 * nnz) (2 ^ 16)`, LSD radix passes otherwise), sorted position ↦ source
   position;
2. the new pointers, `countOffsets b indices` (the inner indices need no sort to be counted);
3. the new inner indices, the outer index of every stored entry (`positions 1 0 a`, one pass over the
   segments) gathered through the permutation (`IndexArray.gather`), in the storage chosen from `a`;
4. the values gathered through the permutation table (`Tensor.Internal.gatherAtKernel` with the table as a
   64-bit index store; `Tensor.gather` needs `X : Type` and `TensorType`, which the signature of
   `compressByInner` does not have): moved, bit for bit.

The facts of the new pattern are proofs: the pointers are `countOffsets` (`offsetsValid_countOffsets`,
`getElem_countOffsets_last`), the new indices are below `a` (`IndexArray.Lemmas.Bounded.gather`), and they increase
within each new segment because the sort is stable (`Tensor.Internal.radixSortAt?_spec`, then
`countOffsets_segment_iff_of_sort` and `outer_lt_of_sort` of `CompressByInnerSpec.lean`). A result of the
kernel is the formula (`Internal.compressByInnerKernel_eq`, by `eq_of_entries` and
`linear_eq_keptPositions_of_sort`).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {a b : Nat}

open SparseVector.Internal CompressedPattern CooTensor.Internal IndexInteger IndexArray.Internal Tensor
open NumLean.Tensor.Lemmas

variable {ι : Type} [IndexInteger ι]

/-! ### The kernel -/

/-- On the store `s` of the inner indices of `L` (the link `hx`), a result of `Tensor.Internal.radixSortAt?` is a stable
sort of the inner indices. -/
theorem Internal.stableSortOf_radixSortAt? (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (hx : Quot.mk _ (wrap s hs) = L.pattern.indices)
    {perm : LookupMap L.pattern.nnz L.pattern.nnz} (h : Tensor.Internal.radixSortAt? s hs b = some perm) :
    Tensor.StableSortOf (fun k => L.pattern.indices[k]) perm.get :=
  Tensor.Internal.radixSortAt?_spec s hs b (fun k => L.pattern.indices[k])
    (fun k hk => (toNat_uget_eq_entry hx k hk).symm) L.pattern.bounded h

/-- The outer indices gathered along a stable sort of the inner indices increase strictly within each
segment of the counted pointers. -/
theorem Internal.sorted_gather_of_sort (L : CompressedLayout X a b)
    {perm : LookupMap L.pattern.nnz L.pattern.nnz}
    (hσ : Tensor.StableSortOf (fun k => L.pattern.indices[k]) perm.get) (o : Fin b) :
    ((L.pattern.positions 1 0 a (Internal.outer_lt L)).gather perm).Sorted
      (Tensor.countOffsets b L.pattern.indices L.pattern.bounded)[o.castSucc]
      (Tensor.countOffsets b L.pattern.indices L.pattern.bounded)[o.succ] := by
  intro i j hi hij hj
  rw [IndexArray.Lemmas.getElem_gather, IndexArray.Lemmas.getElem_gather, CompressedPattern.Lemmas.getElem_positions,
    CompressedPattern.Lemmas.getElem_positions]
  simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  have hij' := Fin.lt_def.1 hij
  have ei := (Internal.countOffsets_segment_iff_of_sort L hσ o i).1 ⟨hi, by omega⟩
  have ej := (Internal.countOffsets_segment_iff_of_sort L hσ o j).1 ⟨by omega, hj⟩
  exact Fin.lt_def.1 (Internal.outer_lt_of_sort L hσ hij (ei.trans ej.symm))

/-- The conversion on the store `s` of the inner indices of `L` (the link `hx`): the stable sort
permutation of the inner indices (`Tensor.Internal.radixSortAt?`, bound `b`), the counted pointers (`countOffsets`),
the outer indices gathered through the permutation (`IndexArray.gather` of `positions 1 0 a`) and the values
gathered through its table (`Tensor.Internal.gatherAtKernel`). `none` where the sort is rejected or the gather
of the values does not fit; the caller then runs the formula. Every fact of the new pattern is a proof. -/
@[specialize] def Internal.compressByInnerKernel [Zero X] (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (_hn : L.pattern.nnz < USize.size)
    (hx : Quot.mk _ (wrap s hs) = L.pattern.indices) : Option (CompressedLayout X b a) :=
  match h : Tensor.Internal.radixSortAt? s hs b with
  | none => none
  | some perm =>
    match Tensor.Internal.gatherAtKernel (ι := UInt64) perm.table (Tensor.Lemmas.LookupMap.table_size perm) L.values
        (fun k hk => Tensor.LookupMap.Internal.uget_table_lt perm k hk) with
    | some vals =>
      some ⟨⟨L.pattern.nnz, Tensor.countOffsets b L.pattern.indices L.pattern.bounded,
        (L.pattern.positions 1 0 a (Internal.outer_lt L)).gather perm,
        Tensor.Lemmas.offsetsValid_countOffsets _ _ _, Tensor.Lemmas.getElem_countOffsets_last _ _ _,
        IndexArray.Lemmas.Bounded.gather (CompressedPattern.Lemmas.bounded_positions L.pattern 1 0 a (Internal.outer_lt L)) perm,
        Internal.sorted_gather_of_sort L (Internal.stableSortOf_radixSortAt? L s hs hx h)⟩,
        vals⟩
    | none => none

/-! ### A result of the kernel is the formula -/

/-- The pointers that two numbers `x, y ≤ N` give are equal when the positions below `N` below them
agree. -/
private theorem eq_of_lt_iff {x y N : Nat} (hx : x ≤ N) (hy : y ≤ N)
    (h : ∀ j, j < N → (j < x ↔ j < y)) : x = y := by
  rcases Nat.lt_trichotomy x y with c | c | c
  · exact absurd ((h x (by omega)).2 c) (Nat.lt_irrefl x)
  · exact c
  · exact absurd ((h y (by omega)).1 c) (Nat.lt_irrefl y)

/-- The kept positions of the formula, at a position `j` of the sort: the inner-major position of the
stored position `perm j`, so its quotient by `a` is the inner index and its remainder the segment. -/
private theorem kept_div_mod (L : CompressedLayout X a b) {σ : Fin L.pattern.nnz → Fin L.pattern.nnz}
    (hσ : Tensor.StableSortOf (fun k => L.pattern.indices[k]) σ) (j : Nat) (hj : j < L.pattern.nnz)
    (hj' : j < (keptPositions (b * a) (Internal.storedByInner L)).length) :
    ((keptPositions (b * a) (Internal.storedByInner L))[j]).divNat =
        ⟨L.pattern.indices[σ ⟨j, hj⟩], L.pattern.bounded _⟩ ∧
      ((keptPositions (b * a) (Internal.storedByInner L))[j]).modNat = L.pattern.outer (σ ⟨j, hj⟩) := by
  have e := List.getElem_of_eq (Internal.linear_eq_keptPositions_of_sort L hσ).symm hj'
  rw [List.getElem_ofFn] at e
  rw [e]
  exact Internal.divNat_modNat_toFin _ _

/-- A result of `compressByInnerKernel` is the formula: the same number of entries (the length of the kept
positions), the same pointers (both count the inner indices), the same indices (the segments of the stored
positions along the sort) and the same values (the stored values along the sort). -/
theorem Internal.compressByInnerKernel_eq [Zero X] (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (hn : L.pattern.nnz < USize.size)
    (hx : Quot.mk _ (wrap s hs) = L.pattern.indices) {r : CompressedLayout X b a}
    (h : Internal.compressByInnerKernel L s hs hn hx = some r) : r = Internal.compressByInnerFormula L := by
  unfold Internal.compressByInnerKernel at h
  split at h
  · cases h
  · rename_i perm hperm
    split at h
    · rename_i vals hvals
      injection h with h
      subst h
      have hσ := Internal.stableSortOf_radixSortAt? L s hs hx hperm
      have hlen := Internal.length_keptPositions_storedByInner L hσ
      refine Internal.eq_of_entries hlen.symm (fun t => ?_) (fun j => ?_) (fun j => ?_)
      · -- the pointers: both count the inner indices, the second along the sort
        show (Tensor.countOffsets b L.pattern.indices L.pattern.bounded)[t] =
          (pointersOfLinear (Internal.patternByInner L))[t]
        refine eq_of_lt_iff ((Tensor.Lemmas.offsetsValid_countOffsets _ _ _).getElem_le t)
          (hlen ▸ (Tensor.Lemmas.offsetsValid_countOffsets _ _ _).getElem_le t) fun j hj => ?_
        have hj' : j < (Internal.patternByInner L).nnz := by
          show j < (keptPositions (b * a) (Internal.storedByInner L)).length
          rw [hlen]; exact hj
        have hkey : (outerOfLinear (Internal.patternByInner L))[(⟨j, hj'⟩ : Fin _)] =
            L.pattern.indices[perm.get ⟨j, hj⟩] := by
          rw [outerOfLinear, IndexArray.Lemmas.getElem_map]
          exact (congrArg (· / a) (getElem_keptIndices _ _ ⟨j, hj'⟩)).trans
            (congrArg Fin.val (kept_div_mod L hσ j hj hj').1)
        rw [Internal.lt_countOffsets_iff_of_sort L hσ t ⟨j, hj⟩, pointersOfLinear,
          Tensor.Lemmas.lt_countOffsets_iff (CompressedPattern.Lemmas.bounded_outerOfLinear _) (CompressedPattern.Lemmas.monotone_outerOfLinear _) t ⟨j, hj'⟩, hkey]
      · -- the indices: the segments of the stored positions along the sort
        rw [IndexArray.Lemmas.getElem_gather, CompressedPattern.Lemmas.getElem_positions]
        refine Eq.trans ?_ (CompressedPattern.Lemmas.getElem_indices_ofLinear (Internal.patternByInner L) ⟨j.1, _⟩).symm
        refine Eq.trans ?_ (congrArg (· % a) (getElem_keptIndices _ _ ⟨j.1, _⟩)).symm
        simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
        exact (congrArg Fin.val (kept_div_mod L hσ j.1 j.2 _).2).symm
      · -- the values: the stored values along the sort
        rw [Tensor.Internal.getElem_gatherAtKernel _ _ _ _ hvals j]
        refine Eq.trans ?_ (Tensor.Lemmas.getElem_ofFn _ _).symm
        have hj' : j.1 < (keptPositions (b * a) (Internal.storedByInner L)).length := by
          rw [hlen]; exact j.2
        obtain ⟨hd, hm⟩ := kept_div_mod L hσ j.1 j.2 hj'
        have hv : L.get ((keptPositions (b * a) (Internal.storedByInner L))[(⟨j.1, hj'⟩ : Fin _)]).modNat
            ((keptPositions (b * a) (Internal.storedByInner L))[(⟨j.1, hj'⟩ : Fin _)]).divNat =
              L.values[perm.get ⟨j.1, j.2⟩] := by
          rw [Fin.getElem_fin, hd, hm]
          exact CompressedLayout.Lemmas.get_of_find_eq_some L _ _ _ ((CompressedPattern.Lemmas.find_eq_some_iff L.pattern _ _ _).2
            ⟨CompressedPattern.Lemmas.start_outer_le L.pattern _, CompressedPattern.Lemmas.lt_stop_outer L.pattern _, rfl⟩)
        have hju : (j.1.toUSize).toNat = j.1 := USize.toNat_toUSize_of_lt _ (Nat.lt_trans j.2 hn)
        refine Eq.trans ?_ hv.symm
        have hread : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) perm.table) (hkm : k.toNat < L.pattern.nnz),
            toNat (uget (ι := UInt64) perm.table k hk) = (perm.get ⟨k.toNat, hkm⟩).1 := fun k hk hkm => by
          rw [toNat_uget_uint64, Tensor.Lemmas.LookupMap.get_val, Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD,
            Buffer.Lemmas.getD_of_lt _ _ hk]
        exact congrArg (fun q => L.values[q]) (Fin.ext ((hread _ _ (by
          rw [hju]; exact j.2)).trans (congrArg (fun q => (perm.get q).1) (Fin.ext hju))))
    · cases h

/-! ### The dispatch -/

/-- The conversion on the store `s` of the inner indices of `L`; the formula where the kernel gives
`none`. -/
@[specialize] def Internal.compressByInnerArray [Zero X] (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (hn : L.pattern.nnz < USize.size)
    (hx : Quot.mk _ (wrap s hs) = L.pattern.indices) : CompressedLayout X b a :=
  match Internal.compressByInnerKernel L s hs hn hx with
  | some r => r
  | none => Internal.compressByInnerFormula L

/-- On the store of the inner indices, `compressByInnerArray` is the formula. -/
theorem Internal.compressByInnerArray_eq [Zero X] (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (hn : L.pattern.nnz < USize.size)
    (hx : Quot.mk _ (wrap s hs) = L.pattern.indices) :
    Internal.compressByInnerArray L s hs hn hx = Internal.compressByInnerFormula L := by
  unfold Internal.compressByInnerArray
  split
  · rename_i r hr
    exact Internal.compressByInnerKernel_eq L s hs hn hx hr
  · rfl

/-- The conversion: the size rule and one match on the storage of the inner indices of `L`, whose branch
runs `compressByInnerArray`. The function passed to `withStorage` is one call. `compressByInner` is this
definition. -/
@[inline] def Internal.compressByInner [Zero X] (L : CompressedLayout X a b) : CompressedLayout X b a :=
  withStorage L.pattern.indices (fun _ => Internal.compressByInnerFormula L)
    (fun s hs hn hx => Internal.compressByInnerArray L s hs hn hx)
    (fun s hs hn hx => Internal.compressByInnerArray_eq L s hs hn hx)

/-- `Internal.compressByInner` is its formula. -/
theorem Internal.compressByInner_eq [Zero X] (L : CompressedLayout X a b) :
    Internal.compressByInner L = Internal.compressByInnerFormula L :=
  withStorage_eq _ _ _ _

/-! ### `compressByInner` -/

/-- The same entries as `L`, compressed by the inner index: the layout with `b` segments over inner
indices below `a`, so that `(compressByInner L).get n o = L.get o n` (`get_compressByInner`). A counting
sort by the inner index: the stable sort permutation of the inner indices (one `bucket?` pass, or LSD radix
passes when `b` is large next to `nnz`), the pointers by counting, the outer indices and the values gathered
through the permutation; `O(nnz)` per sort pass plus `O(a + b)`, with the same arrays and the same value
bits as the formula `Internal.compressByInnerFormula`. -/
@[inline] def compressByInner [Zero X] (L : CompressedLayout X a b) : CompressedLayout X b a :=
  Internal.compressByInner L

/-- The entries of `compressByInner L` are those of `L` with the outer and inner index exchanged:
exact for every `X`, since the values are moved and never added. -/
theorem Lemmas.get_compressByInner [Zero X] (L : CompressedLayout X a b) (o : Fin a) (n : Fin b) :
    L.compressByInner.get n o = L.get o n := by
  rw [compressByInner, Internal.compressByInner_eq]
  exact Internal.get_compressByInnerFormula L o n

attribute [irreducible] compressByInner

end CompressedLayout

end NumLean
