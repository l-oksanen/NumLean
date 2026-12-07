/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Runs.Kernels
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops

/-!
# What the run numbering computes

The specification of `runLoop` and `runNumbers` (`Tensor/Internal/Runs/Kernels.lean`), the numbering of the runs of equal
entries along a sort, used by `CooTensor.compress` (`Sparse/Internal/CooTensor/KernelsSpec.lean`).

`runNumbers` walks the entries of a store `s` along a permutation whose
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
* `RunsOf`, `runNumbers_spec`: along a stable sort of the keys (`Tensor.StableSortOf`, `Tensor/Lookup.lean`), the
  values of `idx` (`IndexInteger.toList idx`) are the distinct keys in increasing order and `slot[k]` is the run
  of `key k` (`RunsOf.slot_eq_iff`: `slot[k] = r ↔ key k = (toList idx)[r]`). A new run is pushed
  (`toList_push`), the last value of `idx` is the previous key, and the writes of the slots go to distinct source
  positions because `perm` is injective (`source_ne`).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger IndexArray.Internal Tensor.LookupMap.Internal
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

end Tensor.Internal

end NumLean
