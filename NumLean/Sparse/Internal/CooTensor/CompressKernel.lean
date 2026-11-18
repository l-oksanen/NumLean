module

public import NumLean.Sparse.Internal.CooTensor.Kernels
public import NumLean.Tensor.RadixSort
public import NumLean.Sparse.Internal.CooTensor.RunsSpec
public import NumLean.Sparse.Internal.CooTensor.ToDenseSpec
public import NumLean.Sparse.Internal.CooTensor.Compress

/-!
# The kernel of `CooTensor.compress` and what it computes

`compressKernel` runs three stages on the store `s` of the positions (entries below `nI`) and the values
`vals`: the stable sort permutation of the positions (`Tensor.radixSortAt?`, `Tensor/RadixSort.lean`), one pass along it
that pushes each distinct position once into a store of the entry type `κ` and writes the run number
`slot[k]` of every entry (`runNumbers`, `Kernels.lean`), and the scatter-add (`scatterAddKernel`) of the
values through `slot` into `replicate 0` of one entry per run. The value of a run is then the sum of its
entries in stored order from `0`, with the accumulator on the left: the fold `(toDense x)[p]`.

* `compressKernel_spec`: the result of the kernel `CompressesTo` the keys and the values: its positions
  are the kept positions (those at which some entry is stored) in increasing order, and the block of a
  kept position is the fold of the entries stored there, in stored order. It is the sort law
  (`radixSortAt?_spec`), the run law (`runNumbers_spec`) and the scatter-add law
  (`getElem_scatterAddKernel`), so that the run numbers being below the number of runs is
  `runNumbers_slot_lt`, not an assumption.

The kernel has no size test of its own: `hn : n < USize.size` is an argument. The dispatch on the storage of the positions
and the choice of `κ` are `Internal.compress` (`CompressDispatch.lean`).
-/

@[expose] public section

namespace NumLean

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal Tensor

universe u' v'

section Compress

variable {Ks : Type u'} {K : Type v'} [ArrayType Ks K] {ι : Type} [IndexInteger ι] {n : Nat}
  {X : Type*} {nX : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [Zero X] [Add X]

/-- `compress` on the store `s` of the positions (entries below `nI`) and the values `vals`, the new
positions stored in `κ`: the stable sort permutation of `s` (`Tensor.radixSortAt?`, `Tensor/RadixSort.lean`), the run
numbering along it (`runNumbers`), and the scatter-add of the values in stored order through the run
numbers into `replicate 0` of `nnz'` entries (`scatterAddKernel`), so that the value of a run is the sum
of its entries in stored order from `0`, with the accumulator on the left: the fold
`(toDense x)[p]`. `none` where a size does not fit or the sort is rejected; the caller then runs the
formula (`compressFormula`).

The run numbers are below the number of runs `nnz'`, the one hypothesis of `scatterAddKernel`:
`runNumbers_slot_lt` proves it, for every order. `hn` is the size rule of the dispatch. -/
@[specialize] def compressKernel (κ : Type) [IndexInteger κ] (nI : Nat) (s : Store ι)
    (hs : size s = n) (vals : Tensor X (Fin n)) (hn : n < USize.size) : Option (Compacted Ks nX) :=
  match radixSortAt? s hs nI with
  | none => none
  | some perm =>
    let r := runNumbers κ s hs perm hn
    match scatterAddKernel (ι := UInt64) (I := Fin (size r.1)) (r.2.1 : Store UInt64) r.2.2 vals
        (runNumbers_slot_lt κ s hs perm hn) with
    | some t => some ⟨size r.1, wrap r.1 rfl, t.data, t.size_data⟩
    | none => none

/-! ### The specification -/

/-- `c` is the compression of the entries `vals` at the positions `key` (below `nI`): the number of
entries of `c` is the number of kept positions, those `p < nI` with some `key k = p`; entry `j` of its
indices is the `j`-th kept position; and block `j` of its values is the fold, in stored order from `0`
with the accumulator on the left, of the values stored at it. -/
structure CompressesTo (c : Compacted Ks nX) {n : Nat} (key : Fin n → Nat) (vals : Tensor X (Fin n))
    (nI : Nat) : Prop where
  nnz_eq : c.nnz = (keptPositions nI (fun p => decide (∃ k, key k = p.1))).length
  indices_get : ∀ (j : Nat) (hj : j < (keptPositions nI (fun p => decide (∃ k, key k = p.1))).length),
    c.indices.get ⟨j, nnz_eq ▸ hj⟩ =
      ((keptPositions nI (fun p => decide (∃ k, key k = p.1)))[j]).1
  values_get : ∀ (j : Nat) (hj : j < (keptPositions nI (fun p => decide (∃ k, key k = p.1))).length),
    HasFlatRepr.get (X := X) c.values (j * nX)
        (by rw [c.size_values, nnz_eq]; exact Nat.mul_add_le_mul_of_lt _ hj) =
      Fin.foldl n (fun acc k =>
        if key k = ((keptPositions nI (fun p => decide (∃ k, key k = p.1)))[j]).1 then acc + vals[k]
        else acc) 0

omit [Zero X] [Add X] in
/-- The block `j` of the flat data of a tensor on `Fin m` is its entry `j`. The same as
`getElem_fromFin_eq_get` of `Internal/SparseVector/OfDenseSpec.lean` (private there), on `Fin m`. -/
theorem get_data_eq_getElem {m : Nat} (t : Tensor X (Fin m)) (j : Nat) (hj : j < m)
    (h : j * nX + nX ≤ ArrayType.size t.data) :
    HasFlatRepr.get (X := X) t.data (j * nX) h = t[(⟨j, hj⟩ : Fin m)] := by
  simp only [Tensor.getElem_eq_get, Tensor.get, Tensor.offset]
  rfl

/-- The result of a run numbering and the scatter-add through it compresses: `idx` holds the distinct
keys in increasing order (`RunsOf`), which are the kept positions, and `t` is the scatter-add of `vals`
through the run numbers `slot`. -/
theorem compressesTo_of_runs {κ : Type} [IndexInteger κ] (nI : Nat) (idx : Store κ)
    (slot : Buffer UInt64) (hslot : size (ι := UInt64) slot = n) (vals : Tensor X (Fin n))
    (key : Fin n → Nat) (hb : ∀ k, key k < nI) (hn : n < USize.size) (hR : RunsOf key idx slot)
    (hbound : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) slot),
      toNat (uget (ι := UInt64) slot k hk) < size idx)
    {t : Tensor X (Fin (size idx))}
    (ht : scatterAddKernel (ι := UInt64) (I := Fin (size idx)) slot hslot vals hbound = some t) :
    CompressesTo (⟨size idx, wrap idx rfl, t.data, t.size_data⟩ : Compacted Ks nX) key vals nI := by
  have hm : size idx < USize.size := lt_of_le_of_lt hR.size_le hn
  have hu : ∀ (j : Nat) (hj : j < size idx), (j.toUSize).toNat < size idx := fun j hj => by
    rw [USize.toNat_toUSize_of_lt j (by omega)]; exact hj
  have hget : ∀ (j : Nat) (hj : j < size idx), (wrap idx rfl).get ⟨j, hj⟩ =
      toNat (uget idx j.toUSize (hu j hj)) := fun j hj =>
    get_wrap_eq_toNat_uget_of_lt idx rfl ⟨j, hj⟩ (by simp only; omega)
  let P : Fin nI → Bool := fun p => decide (∃ k, key k = p.1)
  let g : Nat → Nat := fun j => if h : j < size idx then (wrap idx rfl).get ⟨j, h⟩ else 0
  have hL1 : ((List.range (size idx)).map g).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at hi hj ⊢
    simp only [g, hi, hj, ↓reduceDIte, hget]
    exact hR.lt_of_lt _ _ (hu i hi) (hu j hj)
      (by rw [USize.toNat_toUSize_of_lt i (by omega), USize.toNat_toUSize_of_lt j (by omega)]; exact hij)
  have hL2 : ((keptPositions nI P).map (·.1)).Pairwise (· < ·) :=
    List.Pairwise.map _ (fun _ _ h => h) (pairwise_keptPositions nI P)
  have hmem : ∀ a, a ∈ (List.range (size idx)).map g ↔ a ∈ (keptPositions nI P).map (·.1) := by
    intro a
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨k, hk⟩ := hR.exists_key j.toUSize (hu j hj)
      refine ⟨⟨key k, hb k⟩, (mem_keptPositions nI P _).2 ?_, ?_⟩
      · simp [P]
      · simp only [g, hj, ↓reduceDIte, hget, hk]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, key k = q.1 := by
        simpa [P] using (mem_keptPositions nI P q).1 hq
      have hks : k.1.toUSize.toNat < size (ι := UInt64) slot := by
        rw [USize.toNat_toUSize_of_lt k.1 (by omega)]; omega
      have hr := hR.slot_lt _ hks
      refine ⟨toNat (uget (ι := UInt64) slot k.1.toUSize hks), hr, ?_⟩
      have hr' : (toNat (uget (ι := UInt64) slot k.1.toUSize hks)).toUSize.toNat =
          toNat (uget (ι := UInt64) slot k.1.toUSize hks) := USize.toNat_toUSize_of_lt _ (by omega)
      have := hR.key_slot _ hks _ (by rw [hr']; exact hr) hr'.symm
      simp only [g, hr, ↓reduceDIte, hget]
      rw [this, ← hk]
      congr 1
      exact Fin.ext (USize.toNat_toUSize_of_lt k.1 (by omega))
  have hEq := hL1.eq_of_mem_iff hL2 hmem
  have hlen : size idx = (keptPositions nI P).length := by
    have := congrArg List.length hEq
    simpa using this
  have hidx : ∀ (j : Nat) (hj : j < size idx), (wrap idx rfl).get ⟨j, hj⟩ =
      ((keptPositions nI P)[j]'(hlen ▸ hj)).1 := fun j hj => by
    have := List.getElem_of_eq hEq (i := j) (by simpa using hj)
    simpa [g, hj] using this
  refine ⟨hlen, fun j hj => ?_, fun j hj => ?_⟩
  · exact hidx j (hlen ▸ hj)
  · have hj' : j < size idx := hlen ▸ hj
    rw [get_data_eq_getElem t j hj' _]
    rw [getElem_scatterAddKernel (ι := UInt64) (I := Fin (size idx)) slot hslot vals hbound ht
      (⟨j, hj'⟩ : Fin (size idx))]
    refine congrArg (fun f => Fin.foldl n f 0) (funext fun acc => funext fun k => ?_)
    have hks : k.1.toUSize.toNat < size (ι := UInt64) slot := by
      rw [USize.toNat_toUSize_of_lt k.1 (by omega)]; omega
    have hiff := hR.slot_eq_iff hn k.1.toUSize hks j.toUSize (hu j hj')
    rw [USize.toNat_toUSize_of_lt j (by omega)] at hiff
    have hk : (⟨k.1.toUSize.toNat, hR.size_slot ▸ hks⟩ : Fin n) = k :=
      Fin.ext (USize.toNat_toUSize_of_lt k.1 (by omega))
    rw [hk, ← hget j hj', hidx j hj'] at hiff
    simp only [IndexType.toFin, hiff]
    rfl

/-- **The compression kernel.** For the keys `key` that are the entries of `s` (`hkey`) and below `nI`
(`hb`), and an entry type `κ` that holds every position below `nI` (`hκ`), a result of `compressKernel`
compresses the values: the distinct keys in increasing order, with the fold of the values stored at each. -/
theorem compressKernel_spec (κ : Type) [IndexInteger κ] (nI : Nat) (s : Store ι) (hs : size s = n)
    (vals : Tensor X (Fin n)) (hn : n < USize.size) (key : Fin n → Nat)
    (hkey : ∀ (k : USize) (hk : k.toNat < size s), key ⟨k.toNat, hs ▸ hk⟩ = toNat (uget s k hk))
    (hb : ∀ k, key k < nI) (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v)
    {c : Compacted Ks nX} (hc : compressKernel κ nI s hs vals hn = some c) :
    CompressesTo c key vals nI := by
  unfold compressKernel at hc
  split at hc
  · cases hc
  next perm hperm =>
    have hσ := radixSortAt?_spec s hs nI key hkey hb hperm
    have hκ' : ∀ x : ι, toNat x < nI → toNat (IndexInteger.cast x : κ) = toNat x := fun x hx => by
      simp only [IndexInteger.cast]
      rw [IndexInteger.toUSize_eq]
      exact hκ _ hx
    have hR := runNumbers_spec (κ := κ) s hs perm hn nI key hkey hb hκ' hσ
    dsimp only at hc
    split at hc
    next t ht =>
      cases hc
      exact compressesTo_of_runs nI _ _ (runNumbers κ s hs perm hn).2.2 vals key hb hn hR
        (runNumbers_slot_lt κ s hs perm hn) ht
    next => cases hc

end Compress

end CooTensor.Internal

end NumLean
