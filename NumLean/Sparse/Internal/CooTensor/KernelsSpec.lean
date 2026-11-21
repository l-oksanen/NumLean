module

public import NumLean.Sparse.Internal.CooTensor.Kernels
public import NumLean.Tensor.Internal.Runs.KernelsSpec
public import NumLean.Sparse.Internal.CooTensor.ToDenseFormula
public import NumLean.Sparse.Internal.CooTensor.CompressFormula
public import NumLean.Sparse.Internal.SparseVector.KernelsSpec
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Tensor.RadixSort
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops

/-!
# What the kernels of `CooTensor` compute

The specification of the kernels of `Internal/CooTensor/Kernels.lean`, in two sections, and the use of the run numbering
of `compress`, which is not sparse: `Tensor.Internal.runNumbers` and its laws (`runNumbers_inv`, `runNumbers_slot_lt`,
`RunsOf`, `runNumbers_spec`, `runLoop_congr`) are in `Tensor/Internal/Runs/Kernels.lean` and `KernelsSpec.lean`.

* **The scatter-add kernel** (`fit_of_scatterAddKernel_eq_some`, `getElem_scatterAddKernel`): the law of
  `scatterAddKernel`, the sequential fold of `CooTensor.toDense`, from that of `Tensor.Internal.scatterAddKernel`.
* **The compression kernel** (`compactOfRuns`, `compressRuns`, `compressKernel`, `CompressesTo`, `compressesTo_of_runs`,
  `compressKernel_spec`): the sort, one match on the storage of the table of its permutation, the run numbering at
  the entry type of that store and the scatter-add together. `compressKernel` is defined here and not in `Kernels.lean`
  because its definition uses `runNumbers_slot_lt`, the proof that the run numbers are below the number of runs
  (the hypothesis of `scatterAddKernel`), which is proved in `Tensor/Internal/Runs/KernelsSpec.lean`; the kernel would otherwise
  need this file before it is built.

The dispatch that runs them is in `ToDenseDispatch.lean` and `CompressDispatch.lean`.
-/

@[expose] public section

namespace NumLean

/-! ## The scatter-add kernel

`scatterAddKernel` (`Internal/CooTensor/Kernels.lean`) adds the stored values into `Tensor.replicate 0`, one
whole `X` at a time, through a table that may repeat a position. Its law is the sequential one, with no
distinctness and no law of `X`: the entry `i` of the result is the fold, in table order, of `acc + vals[k]` over the
entries `k` at the position `i`, from `0` (`getElem_scatterAddKernel`). The kernel is that of `Tensor.scatterAdd` at
`dst := replicate 0`, and so is its law (`Tensor.Internal.getElem_scatterAddKernel`,
`Tensor/Internal/ScatterAdd/KernelsSpec.lean`).
-/

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal

universe u v

section Kernel

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι] {nnz : Nat}
  {X : Type*} {I : Type*} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [Zero X] [Add X]

/-- A result of `scatterAddKernel` has passed the size test: no size or product wraps. -/
theorem fit_of_scatterAddKernel_eq_some (s : Store ι) (hs : size s = nnz) (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) {d : Tensor X I}
    (hd : scatterAddKernel s hs vals hb = some d) : ArrayType.ScatterFit nnz nX (nI * nX) := by
  unfold scatterAddKernel at hd
  split at hd
  · next d' hd' => exact Tensor.Internal.fit_of_scatterAddKernel_eq_some s hs _ vals hb hd'
  · cases hd

/-- **The law of `scatterAddKernel`.** The entry `i` of a result is the sum, in table order and from `0` with the
accumulator on the left, of the stored values whose position is `i`: the sequential law, for every `X`. It is the
law of `Tensor.Internal.scatterAddKernel` (`Tensor.Internal.getElem_scatterAddKernel`) at `dst := replicate 0`. -/
theorem getElem_scatterAddKernel (s : Store ι) (hs : size s = nnz) (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) {d : Tensor X I}
    (hd : scatterAddKernel s hs vals hb = some d) (i : I) :
    d[i] = Fin.foldl nnz (fun acc k =>
        if toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge
            (fit_of_scatterAddKernel_eq_some s hs vals hb hd).2.2.2 k.2)) = (toFin i).1 then
          acc + vals[k] else acc) 0 := by
  unfold scatterAddKernel at hd
  split at hd
  · next d' hd' =>
    cases hd
    have h := Tensor.Internal.getElem_scatterAddKernel s hs _ vals hb hd' (toFin i)
    rw [Tensor.Lemmas.getElem_replicate] at h
    exact h
  · cases hd

end Kernel

end CooTensor.Internal

/-! ## The compression kernel and what it computes

`compressKernel` runs three stages on the store `s` of the positions (entries below `nI`) and the values
`vals`: the stable sort permutation of the positions (`Tensor.Internal.radixSortAt?`, `Tensor/RadixSort.lean`), one pass along it
that pushes each distinct position once into a store of the entry type `κ` and writes the run number
`slot[k]` of every entry (`Tensor.Internal.runNumbers`, `Tensor/Internal/Runs/Kernels.lean`), and the scatter-add (`scatterAddKernel`) of the
values through `slot` into `replicate 0` of one entry per run. The value of a run is then the sum of its
entries in stored order from `0`, with the accumulator on the left: the fold `(toDense x)[p]`.

* `compressKernel_spec`: the result of the kernel `CompressesTo` the keys and the values: its positions
  are the kept positions (those at which some entry is stored) in increasing order, and the block of a
  kept position is the fold of the entries stored there, in stored order. It is the sort law
  (`Tensor.Internal.radixSortAt?_spec`), the run law (`runNumbers_spec`) and the scatter-add law
  (`getElem_scatterAddKernel`), so that the run numbers being below the number of runs is
  `runNumbers_slot_lt`, not an assumption.

The kernel has no size test of its own: `hn : n < USize.size` is an argument. The dispatch on the storage of the positions
and the choice of `κ` are `Internal.compress` (`CompressDispatch.lean`).
-/

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal Tensor Tensor.LookupMap.Internal Tensor.Internal
open NumLean.Tensor.Lemmas

universe u' v'

section Compress

variable {Ks : Type u'} {K : Type v'} [ArrayType Ks K] {ι : Type} [IndexInteger ι] {n : Nat}
  {X : Type*} {nX : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [Zero X] [Add X]

omit [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [Zero X] [Add X] in
/-- A property of every value of the function of `matchStorage` is a property of `matchStorage`. -/
private theorem matchStorage_prop {α : Type _} {P : α → Prop} (x : IndexArray n)
    (k : {ι : Type} → [IndexInteger ι] → (s : Store ι) → (h : size s = n) →
      Quot.mk _ (wrap s h) = x → α)
    (hk : ∀ {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n) (hx : Quot.mk _ (wrap s h) = x)
      {ι' : Type} [IndexInteger ι'] (s' : Store ι') (h' : size s' = n) (hx' : Quot.mk _ (wrap s' h') = x),
      k s h hx = k s' h' hx')
    (hP : ∀ {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n) (hx : Quot.mk _ (wrap s h) = x),
      P (k s h hx)) :
    P (matchStorage x k hk) := by
  induction x using Quot.ind with | _ a => ?_
  rcases a with ⟨data, h⟩ | ⟨data, h⟩ | ⟨data, h⟩ <;> exact hP _ _ _

/-- The scatter-add of the values `vals` through the run numbers `r.2` (each below the number of runs `size r.1`:
`hr`, the hypothesis of `scatterAddKernel`) into `replicate 0` of one entry per run, with the runs `r.1` as the
new positions. -/
@[inline] def compactOfRuns {κ : Type} [IndexInteger κ] (vals : Tensor X (Fin n))
    (r : Store κ × { b : Buffer UInt64 // b.size = n })
    (hr : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) r.2.1),
      toNat (uget (ι := UInt64) r.2.1 k hk) < size r.1) : Option (Compacted Ks nX) :=
  match scatterAddKernel (ι := UInt64) (I := Fin (size r.1)) (r.2.1 : Store UInt64) r.2.2 vals hr with
  | some t => some ⟨size r.1, wrap r.1 rfl, t.data, t.size_data⟩
  | none => none

/-- `compactOfRuns` depends on the runs only. -/
theorem compactOfRuns_congr {κ : Type} [IndexInteger κ] (vals : Tensor X (Fin n))
    {r r' : Store κ × { b : Buffer UInt64 // b.size = n }} (e : r = r')
    (hr : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) r.2.1),
      toNat (uget (ι := UInt64) r.2.1 k hk) < size r.1)
    (hr' : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) r'.2.1),
      toNat (uget (ι := UInt64) r'.2.1 k hk) < size r'.1) :
    compactOfRuns (Ks := Ks) vals r hr = compactOfRuns vals r' hr' := by
  subst e; rfl

variable {π : Type} [IndexInteger π]

/-- The run numbering of the positions `s` along the sort permutation whose table has the store `t` (entries below
`n`: `htb`), at the entry type of that store, and the scatter-add of the values through it (`compactOfRuns`). -/
@[specialize] def compressRuns (κ : Type) [IndexInteger κ] (s : Store ι) (hs : size s = n)
    (vals : Tensor X (Fin n)) (hn : n < USize.size) (t : Store π) (ht : size t = n)
    (htb : ∀ k hk, toNat (uget t k hk) < n) : Option (Compacted Ks nX) :=
  compactOfRuns vals (runNumbers κ s hs t ht htb hn) (runNumbers_slot_lt κ s hs t ht htb hn)

/-- Two stores of one table give the same `compressRuns`: they read the same source positions
(`toNat_sourceAt_eq_getElem` through their links), so the run numberings agree (`runLoop_congr`). -/
theorem compressRuns_congr (κ : Type) [IndexInteger κ] (s : Store ι) (hs : size s = n)
    (vals : Tensor X (Fin n)) (hn : n < USize.size) (x : IndexArray n) (t : Store π) (ht : size t = n)
    (hlt : Quot.mk _ (wrap t ht) = x) (htb : ∀ k hk, toNat (uget t k hk) < n) {π' : Type}
    [IndexInteger π'] (t' : Store π') (ht' : size t' = n) (hlt' : Quot.mk _ (wrap t' ht') = x)
    (htb' : ∀ k hk, toNat (uget t' k hk) < n) :
    compressRuns (Ks := Ks) κ s hs vals hn t ht htb = compressRuns κ s hs vals hn t' ht' htb' := by
  have hsrc : ∀ (p : USize) (hp : p.toNat < n),
      (sourceAt t ht htb hn p hp).1 = (sourceAt t' ht' htb' hn p hp).1 := fun p hp =>
    USize.toNat_inj.mp ((toNat_sourceAt_eq_getElem t ht hlt htb hn p hp).trans
      (toNat_sourceAt_eq_getElem t' ht' hlt' htb' hn p hp).symm)
  refine compactOfRuns_congr vals ?_ _ _
  unfold runNumbers
  dsimp only
  by_cases h0 : (0 : USize).toNat < n
  · have e : sourceAt t ht htb hn 0 h0 = sourceAt t' ht' htb' hn 0 h0 := Subtype.ext (hsrc 0 h0)
    simp only [h0, ↓reduceDIte, e]
    exact runLoop_congr s hs t ht htb hn _ _ t' ht' htb' hsrc _ _ rfl _ _ _ _ _ _ _
  · simp only [h0, ↓reduceDIte]

/-- `compress` on the store `s` of the positions (entries below `nI`) and the values `vals`, the new
positions stored in `κ`: the stable sort permutation of `s` (`Tensor.Internal.radixSortAt?`, `Tensor/RadixSort.lean`), the run
numbering along it (`runNumbers`), and the scatter-add of the values in stored order through the run
numbers into `replicate 0` of `nnz'` entries (`scatterAddKernel`), so that the value of a run is the sum
of its entries in stored order from `0`, with the accumulator on the left: the fold
`(toDense x)[p]`. `none` where a size does not fit or the sort is rejected; the caller then runs the
formula (`compressFormula`).

The run numbering reads the table of the permutation from its store: one match on the storage of the table
(`matchStorage`, with no size test: `hn` is the size rule of the dispatch), whose function is one call of
`compressRuns` at the entry type of that store; the bound of the entries is `perm.bounded` through the link.
The run numbers are below the number of runs `nnz'`, the one hypothesis of `scatterAddKernel`:
`runNumbers_slot_lt` proves it, for every order. -/
@[specialize] def compressKernel (κ : Type) [IndexInteger κ] (nI : Nat) (s : Store ι)
    (hs : size s = n) (vals : Tensor X (Fin n)) (hn : n < USize.size) : Option (Compacted Ks nX) :=
  match Tensor.Internal.radixSortAt? s hs nI with
  | none => none
  | some perm =>
    matchStorage perm.table
      (fun t ht hlt => compressRuns κ s hs vals hn t ht (toNat_uget_lt_of_entry_lt hlt perm.bounded))
      (fun {_} [_] t ht hlt {_} [_] t' ht' hlt' => compressRuns_congr κ s hs vals hn perm.table t ht hlt _ t' ht' hlt' _)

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
`getElem_fromFin_eq_get` of `Internal/SparseVector/KernelsSpec.lean` (private there), on `Fin m`. -/
theorem get_data_eq_getElem {m : Nat} (t : Tensor X (Fin m)) (j : Nat) (hj : j < m)
    (h : j * nX + nX ≤ ArrayType.size t.data) :
    HasFlatRepr.get (X := X) t.data (j * nX) h = t[(⟨j, hj⟩ : Fin m)] := by
  simp only [Tensor.Lemmas.getElem_eq_get, Tensor.get, Tensor.offset]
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
  let P : Fin nI → Bool := fun p => decide (∃ k, key k = p.1)
  have hL2 : ((keptPositions nI P).map (·.1)).Pairwise (· < ·) :=
    List.Pairwise.map _ (fun _ _ h => h) (pairwise_keptPositions nI P)
  -- the values of `idx` are the kept positions: both lists are sorted and have the same members
  have hmem : ∀ a, a ∈ toList idx ↔ a ∈ (keptPositions nI P).map (·.1) := by
    intro a
    simp only [List.mem_map]
    constructor
    · intro ha
      obtain ⟨k, rfl⟩ := hR.mem_key a ha
      exact ⟨⟨key k, hb k⟩, (mem_keptPositions nI P _).2 (by simp [P]), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, key k = q.1 := by
        simpa [P] using (mem_keptPositions nI P q).1 hq
      have hks : k.1.toUSize.toNat < size (ι := UInt64) slot := by
        rw [USize.toNat_toUSize_of_lt k.1 (by omega)]; omega
      have := hR.key_slot _ hks
      have hk' : (⟨k.1.toUSize.toNat, hR.size_slot ▸ hks⟩ : Fin n) = k :=
        Fin.ext (USize.toNat_toUSize_of_lt k.1 (by omega))
      rw [hk', hk] at this
      rw [← this]
      exact List.getElem_mem _
  have hEq : toList idx = (keptPositions nI P).map (·.1) := hR.sorted.eq_of_mem_iff hL2 hmem
  have hlen : size idx = (keptPositions nI P).length := by
    rw [← length_toList, hEq, List.length_map]
  have hidx : ∀ (j : Nat) (hj : j < size idx), (wrap idx rfl).get ⟨j, hj⟩ =
      ((keptPositions nI P)[j]'(hlen ▸ hj)).1 := fun j hj => by
    rw [← getElem_toList_wrap idx j (by rw [length_toList]; exact hj), List.getElem_of_eq hEq,
      List.getElem_map]
  refine ⟨hlen, fun j hj => ?_, fun j hj => ?_⟩
  · exact hidx j (hlen ▸ hj)
  · have hj' : j < size idx := hlen ▸ hj
    rw [get_data_eq_getElem t j hj' _]
    rw [getElem_scatterAddKernel (ι := UInt64) (I := Fin (size idx)) slot hslot vals hbound ht
      (⟨j, hj'⟩ : Fin (size idx))]
    refine congrArg (fun f => Fin.foldl n f 0) (funext fun acc => funext fun k => ?_)
    have hks : k.1.toUSize.toNat < size (ι := UInt64) slot := by
      rw [USize.toNat_toUSize_of_lt k.1 (by omega)]; omega
    have hiff := hR.slot_eq_iff k.1.toUSize hks j (by rw [length_toList]; exact hj')
    have hk : (⟨k.1.toUSize.toNat, hR.size_slot ▸ hks⟩ : Fin n) = k :=
      Fin.ext (USize.toNat_toUSize_of_lt k.1 (by omega))
    rw [hk, List.getElem_of_eq hEq, List.getElem_map] at hiff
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
    have hσ := Tensor.Internal.radixSortAt?_spec s hs nI key hkey hb hperm
    have hκ' : ∀ x : ι, toNat x < nI → toNat (IndexInteger.cast x : κ) = toNat x := fun x hx => by
      simp only [IndexInteger.cast]
      rw [IndexInteger.toUSize_eq]
      exact hκ _ hx
    revert hc
    apply matchStorage_prop (P := fun o => o = some c → CompressesTo c key vals nI)
    case hk =>
      exact fun {_} [_] t ht hlt {_} [_] t' ht' hlt' =>
        compressRuns_congr κ s hs vals hn perm.table t ht hlt _ t' ht' hlt' _
    intro π _ t ht hlt hc
    have htb := toNat_uget_lt_of_entry_lt hlt perm.bounded
    have hR := runNumbers_spec (κ := κ) s hs perm t ht hlt htb hn nI key hkey hb hκ' hσ
    unfold compressRuns compactOfRuns at hc
    split at hc
    next u hu =>
      cases hc
      exact compressesTo_of_runs nI _ _ (runNumbers κ s hs t ht htb hn).2.2 vals key hb hn hR
        (runNumbers_slot_lt κ s hs t ht htb hn) hu
    next => cases hc

end Compress

end CooTensor.Internal

end NumLean
