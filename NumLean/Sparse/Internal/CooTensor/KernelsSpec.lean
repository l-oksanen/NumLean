module

public import NumLean.Sparse.Internal.CooTensor.Kernels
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

The specification of the kernels of `Internal/CooTensor/Kernels.lean`, in three sections:

* **The run numbering of `compress`** (`runLoop_inv`, `runNumbers_inv`, `runNumbers_slot_lt`, `RunsOf`,
  `runNumbers_spec`): what `runNumbers` computes along a stable sort of the keys.
* **The scatter-add kernel** (`fit_of_scatterAddKernel_eq_some`, `get_addElem`, `getElem_scatterAddKernel`): the law of
  `scatterAddKernel`, the sequential fold of `CooTensor.toDense`.
* **The compression kernel** (`compactOfRuns`, `compressRuns`, `compressKernel`, `CompressesTo`, `compressesTo_of_runs`,
  `compressKernel_spec`): the sort, one match on the storage of the table of its permutation, the run numbering at
  the entry type of that store and the scatter-add together. `compressKernel` is defined here and not in `Kernels.lean`
  because its definition uses `runNumbers_slot_lt`, the proof that the run numbers are below the number of runs
  (the hypothesis of `scatterAddKernel`), which is proved in the first section; the kernel would otherwise need
  this file before it is built.

The dispatch that runs them is in `ToDenseDispatch.lean` and `CompressDispatch.lean`.
-/

@[expose] public section

namespace NumLean

/-! ## The run numbering of `compress`

`runNumbers` (`Internal/CooTensor/Kernels.lean`) walks the entries of a store `s` along a permutation whose
table has the store `t` (sorted position ↦ source position, read by the store-level `sourceAt` of
`Tensor/Internal/LookupMap/Read.lean`), pushes an entry into a store `idx` when it differs from the previous one,
and writes the number of its run into `slot` at its source position. The statements about the order are about
the `LookupMap` `perm` whose table `t` stores (the link `hlt : Quot.mk _ (wrap t ht) = perm.table`):
`toNat_sourceAt_perm` reads `perm.get` through it.

* `runLoop_inv`, `runNumbers_inv`: the induction principle of the loop, an invariant kept by the two
  branches of a step (repeated entry, new run). The loop is a range loop whose state carries `size idx = runs`
  and `runs ≤ p`, tied to the counter, so it is the fold of its steps (`rangeLoop_eq_foldl_dep`), and the
  invariant goes along the fold (`Fin.foldl_induction`).
* `runNumbers_slot_lt`: for any order, every run number is below the number of runs `size idx`, the
  bound that `scatterAddKernel` needs.
* `runLoop_congr`: the loop reads the order only through `sourceAt`, so two stores of one table give the same
  runs (the well-definedness of the match on the storage of the table in `compressKernel`).
* `RunsOf`, `runNumbers_spec`: along a stable sort of the keys (`Tensor.StableSortOf`, `Tensor/Indirect.lean`), the
  values of `idx` (`IndexInteger.toList idx`) are the distinct keys in increasing order and `slot[k]` is the run
  of `key k` (`RunsOf.slot_eq_iff`: `slot[k] = r ↔ key k = (toList idx)[r]`). A new run is pushed
  (`toList_push`), the last value of `idx` is the previous key, and the writes of the slots go to distinct source
  positions because `perm` is injective (`source_ne`).
-/

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal Tensor Tensor.LookupMap.Internal
open NumLean.Tensor.Lemmas NumLean.Tensor.Lemmas.LookupMap

variable {ι : Type} [IndexInteger ι] {n : Nat}

section Loop

variable {κ : Type} [IndexInteger κ] (s : Store ι) (hs : size s = n) {π : Type} [IndexInteger π] (t : Store π) (ht : size t = n) (htb : ∀ k hk, toNat (uget t k hk) < n)
  (hn : n < USize.size) (nu : USize) (hnu : nu.toNat = n)

/-- The induction principle of `runLoop`: an invariant `Inv P prev runs idx slot` of the sorted position
`P` and the state, kept by the two branches of a step (`heq`: the entry repeats the previous one;
`hne`: it starts a new run), holds at the end, at `P = n`, for some last entry and number of runs. The loop is
a range loop whose state carries `size idx = runs` and `runs ≤ p`, tied to the counter (`rangeLoop_eq_foldl_dep`),
and the invariant goes along the fold of its steps (`Fin.foldl_induction`). -/
theorem runLoop_inv (Inv : Nat → ι → USize → Store κ → Buffer UInt64 → Prop)
    (heq : ∀ (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
      (slot : Buffer UInt64) (hss : (sourceAt t ht htb hn p hp).1.toNat < slot.size)
      (hsrc : (sourceAt t ht htb hn p hp).1.toNat < size s),
      Inv p.toNat prev runs idx slot → uget s (sourceAt t ht htb hn p hp).1 hsrc = prev →
      Inv (p.toNat + 1) prev runs idx (slot.uset (sourceAt t ht htb hn p hp).1 (runs - 1).toUInt64 hss))
    (hne : ∀ (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
      (slot : Buffer UInt64) (hss : (sourceAt t ht htb hn p hp).1.toNat < slot.size)
      (hsrc : (sourceAt t ht htb hn p hp).1.toNat < size s),
      Inv p.toNat prev runs idx slot → ¬ uget s (sourceAt t ht htb hn p hp).1 hsrc = prev →
      Inv (p.toNat + 1) (uget s (sourceAt t ht htb hn p hp).1 hsrc) (runs + 1)
        (push idx (cast (uget s (sourceAt t ht htb hn p hp).1 hsrc)))
        (slot.uset (sourceAt t ht htb hn p hp).1 runs.toUInt64 hss))
    (p : USize) (prev : ι) (runs : USize) (idx : Store κ) (hidx : size idx = runs.toNat)
    (hrp : runs.toNat ≤ p.toNat) (slot : Buffer UInt64) (hslot : slot.size = n) (hpn : p.toNat ≤ n)
    (hinv : Inv p.toNat prev runs idx slot) :
    ∃ (prev' : ι) (runs' : USize), Inv n prev' runs'
      (runLoop s hs t ht htb hn nu hnu p prev runs idx hidx hrp slot hslot).1
      (runLoop s hs t ht htb hn nu hnu p prev runs idx hidx hrp slot hslot).2.1 := by
  -- the state: the previous entry, the number of runs, the store of the runs and the slots
  let σ := ι × USize × Store κ × { b : Buffer UInt64 // b.size = n }
  let P : USize → σ → Prop := fun k st => size st.2.2.1 = st.2.1.toNat ∧ st.2.1.toNat ≤ k.toNat
  have hlt : ∀ k : USize, k < nu → k.toNat < n := fun k hk => hnu ▸ USize.lt_iff_toNat_lt.mp hk
  let step : (k : USize) → k < nu → σ → σ := fun k hk st =>
    have hss : (sourceAt t ht htb hn k (hlt k hk)).1.toNat < st.2.2.2.1.size := by
      rw [st.2.2.2.2]; exact (sourceAt t ht htb hn k (hlt k hk)).2
    have hsrc : (sourceAt t ht htb hn k (hlt k hk)).1.toNat < size s := hs ▸ (sourceAt t ht htb hn k (hlt k hk)).2
    if uget s (sourceAt t ht htb hn k (hlt k hk)).1 hsrc = st.1 then
      (st.1, st.2.1, st.2.2.1, ⟨st.2.2.2.1.uset _ (st.2.1 - 1).toUInt64 hss, by
        rw [Buffer.Lemmas.size_uset]; exact st.2.2.2.2⟩)
    else
      (uget s (sourceAt t ht htb hn k (hlt k hk)).1 hsrc, st.2.1 + 1,
        push st.2.2.1 (cast (uget s (sourceAt t ht htb hn k (hlt k hk)).1 hsrc)),
        ⟨st.2.2.2.1.uset _ st.2.1.toUInt64 hss, by rw [Buffer.Lemmas.size_uset]; exact st.2.2.2.2⟩)
  have hP : ∀ (k : USize) (hk : k < nu) (st : σ), P k st → P (k + 1) (step k hk st) := by
    intro k hk st h
    obtain ⟨ha, hb⟩ := h
    have h1 := USize.toNat_add_one_of_lt hk
    have := hlt k hk
    simp only [step]
    split
    · refine ⟨ha, ?_⟩
      show st.2.1.toNat ≤ (k + 1).toNat
      rw [h1]; omega
    · have hr1 : (st.2.1 + 1).toNat = st.2.1.toNat + 1 :=
        USize.toNat_add_one_of_lt (upper := nu) (USize.lt_iff_toNat_lt.mpr (by omega))
      refine ⟨?_, ?_⟩
      · show size (push st.2.2.1 _) = (st.2.1 + 1).toNat
        rw [size_push, ha, hr1]
      · show (st.2.1 + 1).toNat ≤ (k + 1).toNat
        rw [hr1, h1]; omega
  have hloop := rangeLoop_eq_foldl_dep nu P (fun st : σ => (st.2.2.1, st.2.2.2))
    (fun k st h => runLoop s hs t ht htb hn nu hnu k st.1 st.2.1 st.2.2.1 h.1 h.2 st.2.2.2.1 st.2.2.2.2) step hP
    (fun k st h => by
      rw [runLoop]
      by_cases hk : k < nu
      · simp only [hk, ↓reduceDIte, step]
        split <;> simp only [pushAt_eq]
      · simp only [hk, ↓reduceDIte])
    p (n := n - p.toNat) (by rw [hnu]) (prev, runs, idx, ⟨slot, hslot⟩) ⟨hidx, hrp⟩
  -- the invariant along the fold of the steps
  have hfold := Fin.foldl_induction
    (motive := fun j (st : σ) => Inv (p.toNat + j) st.1 st.2.1 st.2.2.1 st.2.2.2.1)
    (fun st t => step (p.toNat + t.1).toUSize (toUSize_add_lt p nu (by rw [hnu]) t.2) st)
    (prev, runs, idx, ⟨slot, hslot⟩) (by simpa using hinv)
    (fun t st h => by
      have hk := toUSize_add_lt p nu (by rw [hnu]) t.2
      have hkn : ((p.toNat + t.1).toUSize).toNat = p.toNat + t.1 :=
        USize.toNat_toUSize_of_lt _ (by have := t.2; omega)
      have e : ((p.toNat + t.1).toUSize).toNat + 1 = p.toNat + (t.1 + 1) := by rw [hkn]; omega
      have h' : Inv ((p.toNat + t.1).toUSize).toNat st.1 st.2.1 st.2.2.1 st.2.2.2.1 :=
        (congrArg (fun P => Inv P st.1 st.2.1 st.2.2.1 st.2.2.2.1) hkn).mpr h
      simp only [step]
      split
      · next he => exact e ▸ heq _ (hlt _ hk) st.1 st.2.1 st.2.2.1 st.2.2.2.1 _ _ h' he
      · next he => exact e ▸ hne _ (hlt _ hk) st.1 st.2.1 st.2.2.1 st.2.2.2.1 _ _ h' he)
  have hend : p.toNat + (n - p.toNat) = n := by omega
  rw [hloop]
  exact ⟨_, _, hend ▸ hfold⟩

/-- **`runLoop` reads the permutation only through `sourceAt`.** Two stores `t`, `t'` (of any entry types) that
give the same source position at every sorted position give the same run numbering. The dispatch on the storage
of the table (`compressKernel`) needs it: its two stores of one table read the same positions. -/
theorem runLoop_congr {π' : Type} [IndexInteger π'] (t' : Store π') (ht' : size t' = n)
    (htb' : ∀ k hk, toNat (uget t' k hk) < n)
    (hsrc : ∀ (p : USize) (hp : p.toNat < n),
      (sourceAt t ht htb hn p hp).1 = (sourceAt t' ht' htb' hn p hp).1)
    (d : Nat) (p : USize) (hd : n - p.toNat = d) (prev : ι) (runs : USize) (idx : Store κ)
    (hidx : size idx = runs.toNat) (hrp : runs.toNat ≤ p.toNat) (slot : Buffer UInt64) (hslot : slot.size = n) :
    runLoop s hs t ht htb hn nu hnu p prev runs idx hidx hrp slot hslot =
      runLoop s hs t' ht' htb' hn nu hnu p prev runs idx hidx hrp slot hslot := by
  induction d generalizing p prev runs idx hidx hrp slot hslot with
  | zero =>
    have hpu : ¬ p < nu := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [runLoop, runLoop]
    simp only [hpu, ↓reduceDIte]
  | succ d ih =>
    rw [runLoop, runLoop]
    by_cases hpu : p < nu
    · have hp : p.toNat < n := hnu ▸ USize.lt_iff_toNat_lt.mp hpu
      have hd' : n - (p + 1).toNat = d := by rw [USize.toNat_add_one_of_lt hpu]; omega
      have e : sourceAt t ht htb hn p hp = sourceAt t' ht' htb' hn p hp := Subtype.ext (hsrc p hp)
      simp only [hpu, ↓reduceDIte, e]
      split
      · exact ih _ hd' _ _ _ _ _ _ _
      · exact ih _ hd' _ _ _ _ _ _ _
    · simp only [hpu, ↓reduceDIte]

end Loop

/-- The run number `runs - 1` written by a repeated entry, `runs ≥ 1`, as a `UInt64`, is exact. -/
private theorem toNat_toUInt64_sub_one (runs : USize) (h : 1 ≤ runs.toNat) :
    (runs - 1).toUInt64.toNat = runs.toNat - 1 := by
  rw [USize.toNat_toUInt64, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by simpa using h))]
  simp

/-- `runNumbers` through `runLoop_inv`: an invariant that holds after the first sorted position
(`hinit`) and is kept by the two branches of a step holds at the end, for `n ≥ 1`. -/
theorem runNumbers_inv {κ : Type} [IndexInteger κ] (s : Store ι) (hs : size s = n)
    {π : Type} [IndexInteger π] (t : Store π) (ht : size t = n) (htb : ∀ k hk, toNat (uget t k hk) < n) (hn : n < USize.size)
    (Inv : Nat → ι → USize → Store κ → Buffer UInt64 → Prop)
    (heq : ∀ (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
      (slot : Buffer UInt64) (hss : (sourceAt t ht htb hn p hp).1.toNat < slot.size)
      (hsrc : (sourceAt t ht htb hn p hp).1.toNat < size s),
      Inv p.toNat prev runs idx slot → uget s (sourceAt t ht htb hn p hp).1 hsrc = prev →
      Inv (p.toNat + 1) prev runs idx (slot.uset (sourceAt t ht htb hn p hp).1 (runs - 1).toUInt64 hss))
    (hne : ∀ (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
      (slot : Buffer UInt64) (hss : (sourceAt t ht htb hn p hp).1.toNat < slot.size)
      (hsrc : (sourceAt t ht htb hn p hp).1.toNat < size s),
      Inv p.toNat prev runs idx slot → ¬ uget s (sourceAt t ht htb hn p hp).1 hsrc = prev →
      Inv (p.toNat + 1) (uget s (sourceAt t ht htb hn p hp).1 hsrc) (runs + 1)
        (push idx (cast (uget s (sourceAt t ht htb hn p hp).1 hsrc)))
        (slot.uset (sourceAt t ht htb hn p hp).1 runs.toUInt64 hss))
    (hinit : ∀ (h0 : (0 : USize).toNat < n)
      (hss : (sourceAt t ht htb hn 0 h0).1.toNat < (Buffer.replicate n (0 : UInt64)).size)
      (hsrc : (sourceAt t ht htb hn 0 h0).1.toNat < size s),
      Inv 1 (uget s (sourceAt t ht htb hn 0 h0).1 hsrc) 1
        (push (emptyWithCapacity n) (cast (uget s (sourceAt t ht htb hn 0 h0).1 hsrc)))
        ((Buffer.replicate n (0 : UInt64)).uset (sourceAt t ht htb hn 0 h0).1 0 hss))
    (hpos : 0 < n) :
    ∃ (prev : ι) (runs : USize), Inv n prev runs (runNumbers κ s hs t ht htb hn).1
      (runNumbers κ s hs t ht htb hn).2.1 := by
  have h0 : (0 : USize).toNat < n := by simpa using hpos
  unfold runNumbers
  simp only [h0, ↓reduceDIte]
  exact runLoop_inv s hs t ht htb hn _ _ Inv heq hne _ _ _ _ _ _ _ _ (by simp; omega)
    ((show (1 : USize).toNat = 1 by simp) ▸ hinit h0 _ _)

/-! ### The bound of the run numbers -/

/-- The invariant of the bound: `runs ≥ 1` runs pushed, at most one per sorted position so far, and
every slot below `runs`. -/
private def BoundInv {κ : Type} [IndexInteger κ] (P : Nat) (_prev : ι) (runs : USize) (idx : Store κ)
    (slot : Buffer UInt64) : Prop :=
  size idx = runs.toNat ∧ 1 ≤ runs.toNat ∧ runs.toNat ≤ P ∧
    ∀ (k : Nat) (hk : k < slot.size), (slot.get k hk).toNat < runs.toNat

/-- Every run number written by `runNumbers` is below the number of runs, whatever the order `perm`: the
bound that `scatterAddKernel` needs. -/
theorem runNumbers_slot_lt (κ : Type) [IndexInteger κ] (s : Store ι) (hs : size s = n)
    {π : Type} [IndexInteger π] (t : Store π) (ht : size t = n) (htb : ∀ k hk, toNat (uget t k hk) < n) (hn : n < USize.size) (k : USize)
    (hk : k.toNat < size (ι := UInt64) (runNumbers κ s hs t ht htb hn).2.1) :
    toNat (uget (ι := UInt64) (runNumbers κ s hs t ht htb hn).2.1 k hk) <
      size (runNumbers κ s hs t ht htb hn).1 := by
  have hsz : size (ι := UInt64) (runNumbers κ s hs t ht htb hn).2.1 = n :=
    (runNumbers κ s hs t ht htb hn).2.2
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · omega
  obtain ⟨_, runs, hidx, -, -, hslot⟩ := runNumbers_inv s hs t ht htb hn (BoundInv (κ := κ))
    (fun p hp prev runs idx slot hss hsrc ⟨hidx, h1, hle, hslot⟩ _ => by
      refine ⟨hidx, h1, by omega, fun k hk => ?_⟩
      by_cases e : k = (sourceAt t ht htb hn p hp).1.toNat
      · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_left_of_eq_true _ _ (eq_true e.symm), toNat_toUInt64_sub_one _ h1]; omega
      · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm e))]; exact hslot _ _)
    (fun p hp prev runs idx slot hss hsrc ⟨hidx, h1, hle, hslot⟩ _ => by
      have hr1 : (runs + 1).toNat = runs.toNat + 1 := by
        rw [USize.toNat_add_of_lt_size (by rw [USize.toNat_one]; omega), USize.toNat_one]
      refine ⟨by rw [size_push, hidx, hr1], by omega, by omega, fun k hk => ?_⟩
      rw [hr1]
      by_cases e : k = (sourceAt t ht htb hn p hp).1.toNat
      · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_left_of_eq_true _ _ (eq_true e.symm), USize.toNat_toUInt64]; omega
      · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm e))]; have := hslot k (by simpa using hk); omega)
    (fun h0 hss hsrc => by
      refine ⟨by rw [size_push, size_emptyWithCapacity]; simp, by simp, by simp, fun k hk => ?_⟩
      by_cases e : k = (sourceAt t ht htb hn 0 h0).1.toNat
      · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_left_of_eq_true _ _ (eq_true e.symm)]; simp
      · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm e)), Buffer.Lemmas.get_replicate]; simp)
    hpos
  rw [toNat_uget_uint64, hidx]
  exact hslot _ _

/-! ### The runs under a sort -/

/-- The result `(idx, slot)` of a run numbering of the keys `key`: the values of `idx` (`IndexInteger.toList`) are
strictly increasing (`sorted`), the value of `idx` at the run `slot[k]` of every source position `k` is `key k`
(`slot_lt`, `key_slot`), and every value of `idx` is a key (`mem_key`). So `idx` holds the distinct keys in
increasing order, each once, and `slot[k]` is the rank of `key k` among them (`RunsOf.slot_eq_iff`). -/
structure RunsOf {κ : Type} [IndexInteger κ] (key : Fin n → Nat) (idx : Store κ) (slot : Buffer UInt64) :
    Prop where
  size_slot : size (ι := UInt64) slot = n
  size_le : size idx ≤ n
  sorted : (toList idx).Pairwise (· < ·)
  slot_lt : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) slot),
    toNat (uget (ι := UInt64) slot k hk) < size idx
  key_slot : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) slot),
    (toList idx)[toNat (uget (ι := UInt64) slot k hk)]'(by rw [length_toList]; exact slot_lt k hk) =
      key ⟨k.toNat, size_slot ▸ hk⟩
  mem_key : ∀ v ∈ toList idx, ∃ k, v = key k

/-- The run of the source position `k` is `r` exactly when the value `r` of `idx` is `key k`. -/
theorem RunsOf.slot_eq_iff {κ : Type} [IndexInteger κ] {key : Fin n → Nat} {idx : Store κ}
    {slot : Buffer UInt64} (h : RunsOf key idx slot) (k : USize)
    (hk : k.toNat < size (ι := UInt64) slot) (r : Nat) (hr : r < (toList idx).length) :
    toNat (uget (ι := UInt64) slot k hk) = r ↔ key ⟨k.toNat, h.size_slot ▸ hk⟩ = (toList idx)[r] := by
  have hnd : (toList idx).Nodup := h.sorted.imp (fun hab => Nat.ne_of_lt hab)
  have hv : toNat (uget (ι := UInt64) slot k hk) < (toList idx).length := by
    rw [length_toList]; exact h.slot_lt k hk
  rw [← h.key_slot k hk, hnd.getElem_inj_iff]

/-- Through the link `hlt` of the store `t` to the table of `perm`, the source position read by `sourceAt` at
the sorted position `p` is `perm.get p`. -/
theorem toNat_sourceAt_perm (perm : LookupMap n n) {π : Type} [IndexInteger π] (t : Store π)
    (ht : size t = n) (hlt : Quot.mk _ (wrap t ht) = perm.table) (htb : ∀ k hk, toNat (uget t k hk) < n)
    (hn : n < USize.size) (p : USize) (hp : p.toNat < n) :
    (sourceAt t ht htb hn p hp).1.toNat = (perm.get ⟨p.toNat, hp⟩).1 := by
  rw [toNat_sourceAt_eq_getElem t ht hlt]
  rfl

/-- The entry at the sorted position `p` is the key of the source position `perm.get p`, the permutation being
read from the store `t` of its table (the link `hlt`). -/
theorem toNat_uget_sourceAt (s : Store ι) (hs : size s = n) (perm : LookupMap n n) {π : Type}
    [IndexInteger π] (t : Store π) (ht : size t = n) (hlt : Quot.mk _ (wrap t ht) = perm.table)
    (htb : ∀ k hk, toNat (uget t k hk) < n) (hn : n < USize.size) (key : Fin n → Nat)
    (hkey : ∀ (k : USize) (hk : k.toNat < size s), key ⟨k.toNat, hs ▸ hk⟩ = toNat (uget s k hk))
    (p : USize) (hp : p.toNat < n) (hsrc : (sourceAt t ht htb hn p hp).1.toNat < size s) :
    toNat (uget s (sourceAt t ht htb hn p hp).1 hsrc) = key (perm.get ⟨p.toNat, hp⟩) := by
  rw [← hkey]
  congr 1
  exact Fin.ext (toNat_sourceAt_perm perm t ht hlt htb hn p hp)

/-- The invariant of `runLoop` along a sort `perm` of the keys `key`, before the sorted position `P`: the values
of `idx` are `runs ≥ 1` strictly increasing keys, the last one `prev`, which is the key at the sorted position
`P - 1`; the slots of the sorted positions below `P` hold their runs; every value of `idx` is a key. -/
private structure RunState {κ : Type} [IndexInteger κ] (key : Fin n → Nat) (perm : LookupMap n n)
    (P : Nat) (prev : ι) (runs : USize) (idx : Store κ) (slot : Buffer UInt64) : Prop where
  size_idx : size idx = runs.toNat
  one_le : 1 ≤ runs.toNat
  runs_le : runs.toNat ≤ P
  prev_eq : ∀ Q : Fin n, Q.1 + 1 = P → toNat prev = key (perm.get Q)
  last_eq : (toList idx).getLast? = some (toNat prev)
  sorted : (toList idx).Pairwise (· < ·)
  slot_lt : ∀ Q : Fin n, Q.1 < P → ∀ (h : (perm.get Q).1 < slot.size),
    (slot.get (perm.get Q) h).toNat < size idx
  slot_key : ∀ Q : Fin n, Q.1 < P → ∀ (h : (perm.get Q).1 < slot.size),
    (toList idx)[(slot.get (perm.get Q) h).toNat]? = some (key (perm.get Q))
  mem_key : ∀ v ∈ toList idx, ∃ k, v = key k

section Sorted

variable {κ : Type} [IndexInteger κ] (s : Store ι) (hs : size s = n) (perm : LookupMap n n) {π : Type}
  [IndexInteger π] (t : Store π) (ht : size t = n) (hlt : Quot.mk _ (wrap t ht) = perm.table)
  (htb : ∀ k hk, toNat (uget t k hk) < n) (hn : n < USize.size) (bound : Nat) (key : Fin n → Nat)
  (hkey : ∀ (k : USize) (hk : k.toNat < size s), key ⟨k.toNat, hs ▸ hk⟩ = toNat (uget s k hk))
  (hb : ∀ k, key k < bound) (hκ : ∀ x : ι, toNat x < bound → toNat (cast x : κ) = toNat x)
  (hσ : Tensor.StableSortOf key perm.get)

include hlt

/-- A sorted position `Q` below `p` has another source position than `p`: `perm` is injective. -/
private theorem source_ne (hσ : Tensor.StableSortOf key perm.get) (p : USize) (hp : p.toNat < n) (Q : Fin n)
    (hQ : Q.1 < p.toNat) : (perm.get Q).1 ≠ (sourceAt t ht htb hn p hp).1.toNat := fun e => by
  rw [toNat_sourceAt_perm perm t ht hlt htb hn p hp] at e
  have := congrArg Fin.val (hσ.injective (Fin.ext e))
  simp at this; omega

include hkey hσ in
/-- A repeated entry keeps the invariant: its slot gets the last run. -/
private theorem runState_eq (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
    (slot : Buffer UInt64) (hss : (sourceAt t ht htb hn p hp).1.toNat < slot.size)
    (hsrc : (sourceAt t ht htb hn p hp).1.toNat < size s) (st : RunState key perm p.toNat prev runs idx slot)
    (he : uget s (sourceAt t ht htb hn p hp).1 hsrc = prev) :
    RunState key perm (p.toNat + 1) prev runs idx
      (slot.uset (sourceAt t ht htb hn p hp).1 (runs - 1).toUInt64 hss) := by
  have hy := toNat_uget_sourceAt s hs perm t ht hlt htb hn key hkey p hp hsrc
  have hsrcv := toNat_sourceAt_perm perm t ht hlt htb hn p hp
  have h1 := st.one_le
  have hidx := st.size_idx
  have hprev : toNat prev = key (perm.get ⟨p.toNat, hp⟩) := by rw [← hy, he]
  -- the last run is the value `runs - 1` of `idx`
  have hlast : (toList idx)[runs.toNat - 1]? = some (key (perm.get ⟨p.toNat, hp⟩)) := by
    rw [← hprev, ← st.last_eq, List.getLast?_eq_getElem?, length_toList, hidx]
  have hval : ((runs - 1).toUInt64).toNat = runs.toNat - 1 := toNat_toUInt64_sub_one _ h1
  refine ⟨hidx, h1, by have := st.runs_le; omega, fun Q hQ => ?_, st.last_eq, st.sorted,
    fun Q hQ h => ?_, fun Q hQ h => ?_, st.mem_key⟩
  · rw [show Q = ⟨p.toNat, hp⟩ from Fin.ext (show Q.1 = p.toNat by omega), hprev]
  · by_cases e : Q.1 = p.toNat
    · have hQ' : Q = ⟨p.toNat, hp⟩ := Fin.ext e
      subst hQ'
      rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_left_of_eq_true _ _ (eq_true hsrcv), hval]
      omega
    · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_right_of_eq_false _ _
        (eq_false (Ne.symm (source_ne perm t ht hlt htb hn key hσ p hp Q (by omega))))]
      exact st.slot_lt Q (by omega) _
  · by_cases e : Q.1 = p.toNat
    · have hQ' : Q = ⟨p.toNat, hp⟩ := Fin.ext e
      subst hQ'
      rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_left_of_eq_true _ _ (eq_true hsrcv), hval, hlast]
    · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_right_of_eq_false _ _
        (eq_false (Ne.symm (source_ne perm t ht hlt htb hn key hσ p hp Q (by omega))))]
      exact st.slot_key Q (by omega) _

include hkey hb hκ hσ in
/-- A new entry keeps the invariant: it is pushed as a new run (`toList_push`), above the last one, and its slot
gets the new run. -/
private theorem runState_ne (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
    (slot : Buffer UInt64) (hss : (sourceAt t ht htb hn p hp).1.toNat < slot.size)
    (hsrc : (sourceAt t ht htb hn p hp).1.toNat < size s) (st : RunState key perm p.toNat prev runs idx slot)
    (he : ¬ uget s (sourceAt t ht htb hn p hp).1 hsrc = prev) :
    RunState key perm (p.toNat + 1) (uget s (sourceAt t ht htb hn p hp).1 hsrc) (runs + 1)
      (push idx (cast (uget s (sourceAt t ht htb hn p hp).1 hsrc)))
      (slot.uset (sourceAt t ht htb hn p hp).1 runs.toUInt64 hss) := by
  have hy := toNat_uget_sourceAt s hs perm t ht hlt htb hn key hkey p hp hsrc
  have hsrcv := toNat_sourceAt_perm perm t ht hlt htb hn p hp
  have h1 := st.one_le
  have hle := st.runs_le
  have hidx := st.size_idx
  have hprev := st.prev_eq ⟨p.toNat - 1, by omega⟩ (by simp; omega)
  have hprev_lt : toNat prev < key (perm.get ⟨p.toNat, hp⟩) := by
    have hm := hσ.monotone ⟨p.toNat - 1, by omega⟩ ⟨p.toNat, hp⟩ (Fin.mk_le_mk.mpr (by omega))
    have hne : toNat (uget s (sourceAt t ht htb hn p hp).1 hsrc) ≠ toNat prev :=
      fun h => he ((toNat_inj _ _).1 h)
    omega
  have hcast : toNat (cast (uget s (sourceAt t ht htb hn p hp).1 hsrc) : κ) = key (perm.get ⟨p.toNat, hp⟩) := by
    rw [hκ _ (by rw [hy]; exact hb _), hy]
  have hr1 : (runs + 1).toNat = runs.toNat + 1 := by
    rw [USize.toNat_add_of_lt_size (by rw [USize.toNat_one]; omega), USize.toNat_one]
  have hL : toList (push idx (cast (uget s (sourceAt t ht htb hn p hp).1 hsrc) : κ)) =
      toList idx ++ [key (perm.get ⟨p.toNat, hp⟩)] := by rw [toList_push, hcast]
  have hsize : size (push idx (cast (uget s (sourceAt t ht htb hn p hp).1 hsrc) : κ)) = size idx + 1 := size_push _ _
  -- every old value is at most the last one, `prev`
  have hle_prev : ∀ v ∈ toList idx, v ≤ toNat prev := by
    intro v hv
    have hsplit := List.dropLast_append_getLast? (toNat prev) st.last_eq
    rw [← hsplit, List.mem_append, List.mem_singleton] at hv
    have hs' := st.sorted
    rw [← hsplit, List.pairwise_append] at hs'
    rcases hv with hv | hv
    · exact Nat.le_of_lt (hs'.2.2 v hv _ (List.mem_singleton_self _))
    · exact Nat.le_of_eq hv
  refine ⟨by rw [hsize, hidx, hr1], by omega, by omega, fun Q hQ => ?_, ?_, ?_, fun Q hQ h => ?_,
    fun Q hQ h => ?_, fun v hv => ?_⟩
  · rw [show Q = ⟨p.toNat, hp⟩ from Fin.ext (show Q.1 = p.toNat by omega), hy]
  · rw [hL, List.getLast?_concat, hy]
  · rw [hL, List.pairwise_append]
    exact ⟨st.sorted, List.pairwise_singleton _ _, fun v hv w hw => by
      rw [List.mem_singleton] at hw; subst hw; exact Nat.lt_of_le_of_lt (hle_prev v hv) hprev_lt⟩
  · rw [hsize]
    by_cases e : Q.1 = p.toNat
    · have hQ' : Q = ⟨p.toNat, hp⟩ := Fin.ext e
      subst hQ'
      rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_left_of_eq_true _ _ (eq_true hsrcv), USize.toNat_toUInt64]
      omega
    · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_right_of_eq_false _ _
        (eq_false (Ne.symm (source_ne perm t ht hlt htb hn key hσ p hp Q (by omega))))]
      have := st.slot_lt Q (by omega) (by simpa using h)
      omega
  · rw [hL]
    by_cases e : Q.1 = p.toNat
    · have hQ' : Q = ⟨p.toNat, hp⟩ := Fin.ext e
      subst hQ'
      rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_left_of_eq_true _ _ (eq_true hsrcv), USize.toNat_toUInt64, ← hidx,
        ← length_toList, List.getElem?_concat_length]
    · rw [Buffer.Lemmas.get_uset_eq_ite, ite_eq_right_of_eq_false _ _
        (eq_false (Ne.symm (source_ne perm t ht hlt htb hn key hσ p hp Q (by omega))))]
      have := st.slot_lt Q (by omega) (by simpa using h)
      rw [List.getElem?_append_left (by rw [length_toList]; exact this)]
      exact st.slot_key Q (by omega) _
  · rw [hL, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | hv
    · exact st.mem_key v hv
    · exact ⟨_, hv⟩

include hkey hb hκ in
/-- The invariant after the first sorted position. -/
private theorem runState_init (h0 : (0 : USize).toNat < n)
    (hss : (sourceAt t ht htb hn 0 h0).1.toNat < (Buffer.replicate n (0 : UInt64)).size)
    (hsrc : (sourceAt t ht htb hn 0 h0).1.toNat < size s) :
    RunState key perm 1 (uget s (sourceAt t ht htb hn 0 h0).1 hsrc) 1
      (push (emptyWithCapacity n) (cast (uget s (sourceAt t ht htb hn 0 h0).1 hsrc) : κ))
      ((Buffer.replicate n (0 : UInt64)).uset (sourceAt t ht htb hn 0 h0).1 0 hss) := by
  have hy := toNat_uget_sourceAt s hs perm t ht hlt htb hn key hkey 0 h0 hsrc
  have hL : toList (push (emptyWithCapacity n) (cast (uget s (sourceAt t ht htb hn 0 h0).1 hsrc) : κ)) =
      [key (perm.get ⟨(0 : USize).toNat, h0⟩)] := by
    rw [toList_push, toList_emptyWithCapacity, List.nil_append, hκ _ (by rw [hy]; exact hb _), hy]
  have hQ0 : ∀ Q : Fin n, Q.1 < 1 → Q = ⟨(0 : USize).toNat, h0⟩ := fun Q hQ => Fin.ext (by simp; omega)
  refine ⟨by rw [size_push, size_emptyWithCapacity]; simp, by simp, by simp, fun Q hQ => ?_, ?_,
    by rw [hL]; exact List.pairwise_singleton _ _, fun Q hQ h => ?_, fun Q hQ h => ?_, fun v hv => ?_⟩
  · rw [hQ0 Q (by omega), hy]
  · rw [hL, hy]; rfl
  · rw [size_push, size_emptyWithCapacity, Buffer.Lemmas.get_uset_eq_ite]
    split
    · simp
    · rw [Buffer.Lemmas.get_replicate]; simp
  · have hQ' := hQ0 Q hQ
    subst hQ'
    rw [hL, Buffer.Lemmas.get_uset_eq_ite, ite_eq_left_of_eq_true _ _ (eq_true (toNat_sourceAt_perm perm t ht hlt htb hn 0 h0))]
    rfl
  · rw [hL, List.mem_singleton] at hv
    exact ⟨_, hv⟩

include hkey hb hκ hσ in
/-- The run numbering along a stable sort `perm` of the keys `key` (the entries of `s`, `hkey`, all below
`bound`, `hb`), into a store of `κ` that holds them (`hκ`): the distinct keys in increasing order and the
run of every source position. -/
theorem runNumbers_spec :
    RunsOf key (runNumbers κ s hs t ht htb hn).1 (runNumbers κ s hs t ht htb hn).2.1 := by
  have hsz : size (ι := UInt64) (runNumbers κ s hs t ht htb hn).2.1 = n := (runNumbers κ s hs t ht htb hn).2.2
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hidx : toList (runNumbers κ s hs t ht htb hn).1 = [] := by
      have h0' : ¬ (0 : USize).toNat < n := by simp; omega
      unfold runNumbers
      simp only [h0', ↓reduceDIte]
      exact toList_emptyWithCapacity 0
    have hidx' : size (runNumbers κ s hs t ht htb hn).1 = 0 := by rw [← length_toList, hidx]; rfl
    exact ⟨hsz, by omega, by rw [hidx]; exact List.Pairwise.nil, fun _ hk => by omega,
      fun _ hk => by omega, fun v hv => by rw [hidx] at hv; simp at hv⟩
  obtain ⟨_, runs, st⟩ := runNumbers_inv s hs t ht htb hn (RunState (κ := κ) key perm)
    (runState_eq s hs perm t ht hlt htb hn key hkey hσ) (runState_ne s hs perm t ht hlt htb hn bound key hkey hb hκ hσ)
    (runState_init s hs perm t ht hlt htb hn bound key hkey hb hκ) hpos
  have hpre : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) (runNumbers κ s hs t ht htb hn).2.1),
      ∃ Q : Fin n, (perm.get Q).1 = k.toNat := fun k hk => by
    obtain ⟨Q, hQ⟩ := (Tensor.Lemmas.StableSortOf.surjective hσ) ⟨k.toNat, by omega⟩
    exact ⟨Q, by rw [hQ]⟩
  have hslot_lt : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) (runNumbers κ s hs t ht htb hn).2.1),
      toNat (uget (ι := UInt64) (runNumbers κ s hs t ht htb hn).2.1 k hk) < size (runNumbers κ s hs t ht htb hn).1 :=
    fun k hk => by
      obtain ⟨Q, hQ⟩ := hpre k hk
      rw [toNat_uget_uint64]
      simp only [← hQ]
      exact st.slot_lt Q Q.2 _
  refine ⟨hsz, by have := st.runs_le; have := st.size_idx; omega, st.sorted, hslot_lt, fun k hk => ?_,
    st.mem_key⟩
  obtain ⟨Q, hQ⟩ := hpre k hk
  have h := st.slot_key Q Q.2 (by rw [hQ]; exact hk)
  have e : (⟨k.toNat, hsz ▸ hk⟩ : Fin n) = perm.get Q := Fin.ext hQ.symm
  rw [e, ← Option.some_inj, ← h, List.getElem?_eq_getElem]
  · congr 2
    rw [toNat_uget_uint64]
    simp only [← hQ]
  · rw [length_toList]; exact st.slot_lt Q Q.2 _

end Sorted

end CooTensor.Internal

/-! ## The scatter-add kernel

`scatterAddKernel` (`Internal/CooTensor/Kernels.lean`) adds the stored values into `Tensor.replicate 0`, one
whole `X` at a time, through a table that may repeat a position. Its law is the sequential one, with no
distinctness and no law of `X`: the entry `i` of the result is the fold, in table order, of `acc + vals[k]` over the
entries `k` at the position `i`, from `0` (`getElem_scatterAddKernel`). It is the scatter lemma of
`Internal/SparseVector/KernelsSpec.lean` (`scatter_obs_eq_foldl`) applied once to the unfolding of `blocksLoop`, at the
level of whole `X`s.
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
    (hd : scatterAddKernel s hs vals hb = some d) : ScatterFit nX nI nnz := by
  unfold scatterAddKernel at hd
  split at hd
  · assumption
  · cases hd

omit [HasDefaultFlatRepr X Ks] [Zero X] in
/-- **The law of `addElem`.** Read as an `X` at the block `q * nX`, the result is `out[q] + vals[src]` if the
destination offset is that block (`dst = p * nX`, `p = q`) and `out[q]` otherwise: `X`'s own `+`, the
accumulator on the left. -/
theorem get_addElem (vals : Ks) (src dst w : USize) (hw : w.toNat = nX) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks) (hout : ArrayType.size out = m)
    (p q : Nat) (hp : dst.toNat = p * nX) (hq : q * nX + nX ≤ m) :
    HasFlatRepr.get (X := X) (addElem (X := X) vals src dst w hw m hsrc hv hdst hm out hout).1 (q * nX)
        (by rw [(addElem (X := X) vals src dst w hw m hsrc hv hdst hm out hout).2]; exact hq) =
      if p = q then
        HasFlatRepr.get (X := X) out (q * nX) (by rw [hout]; exact hq) +
          HasFlatRepr.get (X := X) vals src.toNat (hw ▸ hsrc)
      else HasFlatRepr.get (X := X) out (q * nX) (by rw [hout]; exact hq) := by
  have h2 : dst.toNat + nX ≤ ArrayType.size out := by rw [hout]; exact hw ▸ hdst
  have hcongr : ∀ (a b : Ks) (hab : a = b) (o : Nat) (h1 : o + nX ≤ ArrayType.size a)
      (h2 : o + nX ≤ ArrayType.size b), HasFlatRepr.get (X := X) a o h1 = HasFlatRepr.get (X := X) b o h2 := by
    intro a b hab o h1 h2; exact HasFlatRepr.get_congr a b hab o o rfl h1 h2
  have hoff : ∀ (a : Ks) (o o' : Nat) (hoo : o = o') (h1 : o + nX ≤ ArrayType.size a)
      (h2 : o' + nX ≤ ArrayType.size a), HasFlatRepr.get (X := X) a o h1 = HasFlatRepr.get (X := X) a o' h2 := by
    intro a o o' hoo h1 h2; exact HasFlatRepr.get_congr a a rfl o o' hoo h1 h2
  have hset : (addElem (X := X) vals src dst w hw m hsrc hv hdst hm out hout).1 =
      HasFlatRepr.set out dst.toNat
        (HasFlatRepr.get (X := X) out dst.toNat h2 + HasFlatRepr.get (X := X) vals src.toNat (hw ▸ hsrc)) h2 := by
    simp only [addElem, HasFlatRepr.uset_eq, HasFlatRepr.uget_eq]
  rw [hcongr _ _ hset _ _ (HasFlatRepr.le_size_set_of_le _ _ _ _ h2 (by rw [hout]; exact hq))]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true]
    rw [hoff _ _ dst.toNat (by omega) _ (HasFlatRepr.le_size_set _ _ _ h2), HasFlatRepr.get_set_eq]
    congr 1
    exact hoff _ _ _ (by omega) _ _
  · simp only [hpq, ite_false]
    rw [HasFlatRepr.get_set_ne _ _ _ _ h2 (by
      rcases Nat.mul_add_le_or_mul_add_le_of_ne nX hpq with h | h
      · right; omega
      · left; omega)]

/-- **The law of `scatterAddKernel`.** The entry `i` of a result is the sum, in table order and from `0` with the
accumulator on the left, of the stored values whose position is `i`: the sequential law, for every `X`. -/
theorem getElem_scatterAddKernel (s : Store ι) (hs : size s = nnz) (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) {d : Tensor X I}
    (hd : scatterAddKernel s hs vals hb = some d) (i : I) :
    d[i] = Fin.foldl nnz (fun acc k =>
        if toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge
            (fit_of_scatterAddKernel_eq_some s hs vals hb hd).2.2.2.2 k.2)) = (toFin i).1 then
          acc + vals[k] else acc) 0 := by
  have hfit := fit_of_scatterAddKernel_eq_some s hs vals hb hd
  have hn := hfit.2.2.2.2
  unfold scatterAddKernel at hd
  simp only [hfit, ↓reduceDIte] at hd
  · obtain rfl := Option.some.inj hd
    have hww : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
    have hmul1 : ∀ k : USize, k.toNat < nnz → (k * nX.toUSize).toNat = k.toNat * nX := by
      intro k hk
      have : k.toNat * nX < USize.size := by
        have := Nat.mul_le_mul_right nX (Nat.le_of_lt hk); have := hfit.2.2.2.1; omega
      rw [USize.toNat_mul_of_lt _ _ (by rw [hww]; exact this), hww]
    have hmul2 : ∀ (k : USize) (hks : k.toNat < size s),
        (IndexInteger.toUSize (uget s k hks) * nX.toUSize).toNat = toNat (uget s k hks) * nX := by
      intro k hks
      have := Nat.mul_add_le_mul_of_lt nX (hb k hks)
      have := hfit.2.2.1
      rw [IndexInteger.toUSize_eq]
      exact USize.toNat_toUSize_mul_toUSize _ _ (by omega)
    let σ := { o : Ks // ArrayType.size o = nI * nX }
    let step : (k : USize) → k.toNat < nnz → σ → σ := fun k hk st =>
      addElem (X := X) vals.data (k * nX.toUSize)
        (IndexInteger.toUSize (uget s k (hs ▸ hk)) * nX.toUSize) nX.toUSize hww (nI * nX)
        (by rw [hmul1 k hk, hww, vals.size_data]; exact Nat.mul_add_le_mul_of_lt _ hk)
        (by rw [vals.size_data]; have := hfit.2.2.2.1; omega)
        (by rw [hmul2 k (hs ▸ hk), hww]; exact Nat.mul_add_le_mul_of_lt _ (hb k (hs ▸ hk)))
        hfit.2.2.1 st.1 st.2
    let obs : Fin nI → σ → X := fun q st =>
      HasFlatRepr.get (X := X) st.1 (q.1 * nX) (by rw [st.2]; exact Nat.mul_add_le_mul_of_lt _ q.2)
    let idx : Fin nnz → Fin nI := fun k =>
      ⟨toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge hn k.2)), hb _ _⟩
    have key := scatter_obs_eq_foldl (σ := σ) (α := X) hn
      (fun k st => ArrayType.Internal.blocksLoop s vals.data nX nnz (nI * nX) hs vals.size_data
        (fun k hk => by have := hb k hk; exact Nat.mul_add_le_mul_of_lt _ this) hfit.1 hfit.2.2.1
        hfit.2.2.2.1 hfit.2.2.2.2 (addElem (X := X)) k st.1 st.2)
      step obs idx (fun k acc => acc + vals[k])
      (by
        intro k st
        rw [ArrayType.Internal.blocksLoop]
        by_cases hk : k.toNat < nnz
        · have hk' : k < nnz.toUSize := by
            rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt nnz hn]; exact hk
          simp only [hk, hk', ↓reduceDIte]
          rfl
        · have hk' : ¬ k < nnz.toUSize := by
            rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt nnz hn]; exact hk
          simp only [hk, hk', ↓reduceDIte]
          rfl)
      (by
        intro k hk st q
        obtain ⟨qv, hqv⟩ := q
        have hks : k.toNat < size s := hs ▸ hk
        have hidx : (idx ⟨k.toNat, hk⟩).1 = toNat (uget s k hks) :=
          congrArg toNat (uget_congr s (USize.ofNat_toNat (x := k)) _ hks)
        have hv : vals[(⟨k.toNat, hk⟩ : Fin nnz)] =
            HasFlatRepr.get (X := X) vals.data (k.toNat * nX)
              (by rw [vals.size_data]; exact Nat.mul_add_le_mul_of_lt _ hk) := rfl
        simp only [obs, step]
        rw [get_addElem _ _ _ _ _ _ _ _ _ _ _ _ (toNat (uget s k hks)) qv (hmul2 k hks)
          (Nat.mul_add_le_mul_of_lt _ hqv)]
        by_cases hq : toNat (uget s k hks) = qv
        · subst hq
          rw [ite_eq_left (Fin.ext hidx), ite_eq_left rfl, hv]
          congr 2
          exact hmul1 k hk
        · rw [ite_eq_right (fun h => hq (hidx.symm.trans (congrArg Fin.val h))), ite_eq_right hq])
      ⟨(Tensor.replicate (X := X) (I := I) (0 : X)).data,
        (Tensor.replicate (X := X) (I := I) (0 : X)).size_data⟩ (toFin i)
    have h0 : obs (toFin i) ⟨(Tensor.replicate (X := X) (I := I) (0 : X)).data,
        (Tensor.replicate (X := X) (I := I) (0 : X)).size_data⟩ = 0 :=
      HasFlatRepr.get_replicate_eq nI 0 _ (toFin i).2
    refine (rfl : _ = obs (toFin i) ⟨_, _⟩).trans (key.trans ?_)
    rw [h0]
    congr 1
    funext acc k
    simp only [idx, Fin.ext_iff]

end Kernel

end CooTensor.Internal

/-! ## The compression kernel and what it computes

`compressKernel` runs three stages on the store `s` of the positions (entries below `nI`) and the values
`vals`: the stable sort permutation of the positions (`Tensor.Internal.radixSortAt?`, `Tensor/RadixSort.lean`), one pass along it
that pushes each distinct position once into a store of the entry type `κ` and writes the run number
`slot[k]` of every entry (`runNumbers`, `Kernels.lean`), and the scatter-add (`scatterAddKernel`) of the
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

open IndexInteger IndexArray.Internal SparseVector.Internal Tensor Tensor.LookupMap.Internal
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
