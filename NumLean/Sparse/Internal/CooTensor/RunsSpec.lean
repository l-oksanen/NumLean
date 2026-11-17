module

public import NumLean.Sparse.Internal.CooTensor.Kernels
public import NumLean.Sparse.Internal.CooTensor.SortSpec
public import NumLean.Sparse.Internal.IndexArray.IndexIntegerLemmas

/-!
# What the run numbering of `compress` computes

`runNumbers` (`Internal/CooTensor/Kernels.lean`) walks the entries of a store `s` along a permutation
`perm` (sorted position ↦ source position, read by `sourceAt`), pushes an entry into a store `idx` when it
differs from the previous one, and writes the number of its run into `slot` at its source position.

* `toNat_sourceAt`: `sourceAt` reads `perm.get`.
* `runLoop_inv`, `runNumbers_inv`: the induction principle of the loop, an invariant kept by the two
  branches of a step (repeated entry, new run).
* `runNumbers_slot_lt`: for any `perm`, every run number is below the number of runs `size idx`, the
  bound that `scatterAddKernel` needs.
* `RunsOf`, `runNumbers_spec`: along a stable sort of the keys (`StableSortOf`, `SortSpec.lean`), `idx`
  holds the distinct keys in increasing order and `slot[k]` is the run of `key k`
  (`RunsOf.slot_eq_iff`: `slot[k] = r ↔ key k = idx[r]`). The writes go to distinct source positions
  because `perm` is injective.
-/

@[expose] public section

namespace NumLean

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal Tensor

variable {ι : Type} [IndexInteger ι] {n : Nat}

/-- The source position read by `sourceAt` at the sorted position `p` is `perm.get p`. -/
theorem toNat_sourceAt (perm : LookupMap n n) (hn : n < USize.size) (p : USize) (hp : p.toNat < n) :
    (sourceAt perm hn p hp).1.toNat = (perm.get ⟨p.toNat, hp⟩).1 := by
  have hpt : p.toNat < perm.table.size := by rw [perm.table_size]; exact hp
  have hw := uget_table_lt perm p hpt
  simp only [sourceAt, LookupMap.get_val]
  rw [show (perm.table.uget p hpt).toUSize.toNat = (perm.table.uget p hpt).toNat from
    toNat_toUSize (ι := UInt64) _ (by show (perm.table.uget p hpt).toNat < USize.size; omega)]
  rw [Buffer.getNat!_eq, Buffer.get!_eq_getD, Buffer.getD_of_lt _ _ hpt, ← Buffer.uget_eq_get]

section Loop

variable {κ : Type} [IndexInteger κ] (s : Store ι) (hs : size s = n) (perm : LookupMap n n)
  (hn : n < USize.size) (nu : USize) (hnu : nu.toNat = n)

/-- The induction principle of `runLoop`: an invariant `Inv P prev runs idx slot` of the sorted position
`P` and the state, kept by the two branches of a step (`heq`: the entry repeats the previous one;
`hne`: it starts a new run), holds at the end, at `P = n`, for some last entry and number of runs. -/
theorem runLoop_inv (Inv : Nat → ι → USize → Store κ → Buffer UInt64 → Prop)
    (heq : ∀ (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
      (slot : Buffer UInt64) (hss : (sourceAt perm hn p hp).1.toNat < slot.size)
      (hsrc : (sourceAt perm hn p hp).1.toNat < size s),
      Inv p.toNat prev runs idx slot → uget s (sourceAt perm hn p hp).1 hsrc = prev →
      Inv (p.toNat + 1) prev runs idx (slot.uset (sourceAt perm hn p hp).1 (runs - 1).toUInt64 hss))
    (hne : ∀ (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
      (slot : Buffer UInt64) (hss : (sourceAt perm hn p hp).1.toNat < slot.size)
      (hsrc : (sourceAt perm hn p hp).1.toNat < size s),
      Inv p.toNat prev runs idx slot → ¬ uget s (sourceAt perm hn p hp).1 hsrc = prev →
      Inv (p.toNat + 1) (uget s (sourceAt perm hn p hp).1 hsrc) (runs + 1)
        (push idx (cast (uget s (sourceAt perm hn p hp).1 hsrc)))
        (slot.uset (sourceAt perm hn p hp).1 runs.toUInt64 hss))
    (d : Nat) :
    ∀ (p : USize) (prev : ι) (runs : USize) (idx : Store κ) (slot : Buffer UInt64)
      (hslot : slot.size = n), n - p.toNat = d → p.toNat ≤ n → Inv p.toNat prev runs idx slot →
      ∃ (prev' : ι) (runs' : USize), Inv n prev' runs'
        (runLoop s hs perm hn nu hnu p prev runs idx slot hslot).1
        (runLoop s hs perm hn nu hnu p prev runs idx slot hslot).2.1 := by
  induction d with
  | zero =>
    intro p prev runs idx slot hslot hd hpn hinv
    have hpu : ¬ p < nu := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [runLoop]; simp only [hpu, ↓reduceDIte]
    exact ⟨prev, runs, (show p.toNat = n by omega) ▸ hinv⟩
  | succ d ih =>
    intro p prev runs idx slot hslot hd hpn hinv
    have hp : p.toNat < n := by omega
    have hpu : p < nu := USize.lt_iff_toNat_lt.mpr (by omega)
    have hp1 : (p + 1).toNat = p.toNat + 1 := USize.toNat_succ_of_lt p (by omega)
    rw [runLoop]; simp only [hpu, ↓reduceDIte]
    split
    · next he =>
      exact ih _ _ _ _ _ _ (by omega) (by omega) (hp1 ▸ heq p hp prev runs idx slot _ _ hinv he)
    · next he =>
      exact ih _ _ _ _ _ _ (by omega) (by omega) (hp1 ▸ hne p hp prev runs idx slot _ _ hinv he)

end Loop

/-- The run number `runs - 1` written by a repeated entry, `runs ≥ 1`, as a `UInt64`, is exact. -/
private theorem toNat_toUInt64_sub_one (runs : USize) (h : 1 ≤ runs.toNat) :
    (runs - 1).toUInt64.toNat = runs.toNat - 1 := by
  rw [USize.toNat_toUInt64, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by simpa using h))]
  simp

/-- Entry `i` of a buffer written at `i`. -/
private theorem get_uset_self (slot : Buffer UInt64) (i : USize) (v : UInt64) (hi : i.toNat < slot.size)
    (k : Nat) (hk : k < (slot.uset i v hi).size) (e : k = i.toNat) :
    (slot.uset i v hi).get k hk = v := by
  subst e
  simp only [Buffer.uset_eq_set]
  exact Buffer.get_set_eq _ _ _ _ _

/-- Entry `k ≠ i` of a buffer written at `i` is the old one. -/
private theorem get_uset_of_ne (slot : Buffer UInt64) (i : USize) (v : UInt64)
    (hi : i.toNat < slot.size) (k : Nat) (hk : k < (slot.uset i v hi).size) (e : k ≠ i.toNat) :
    (slot.uset i v hi).get k hk = slot.get k (by simpa using hk) := by
  simp only [Buffer.uset_eq_set]
  exact Buffer.get_set_ne _ _ _ _ _ e _

/-- An entry of a `UInt64` store read with `uget` is the `Buffer` entry. -/
private theorem toNat_uget_uint64 (b : Buffer UInt64) (k : USize) (hk : k.toNat < size (ι := UInt64) b) :
    toNat (uget (ι := UInt64) b k hk) = (b.get k.toNat hk).toNat := by
  show (b.uget k hk).toNat = _
  rw [Buffer.uget_eq_get]

/-- `runNumbers` through `runLoop_inv`: an invariant that holds after the first sorted position
(`hinit`) and is kept by the two branches of a step holds at the end, for `n ≥ 1`. -/
theorem runNumbers_inv {κ : Type} [IndexInteger κ] (s : Store ι) (hs : size s = n)
    (perm : LookupMap n n) (hn : n < USize.size)
    (Inv : Nat → ι → USize → Store κ → Buffer UInt64 → Prop)
    (heq : ∀ (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
      (slot : Buffer UInt64) (hss : (sourceAt perm hn p hp).1.toNat < slot.size)
      (hsrc : (sourceAt perm hn p hp).1.toNat < size s),
      Inv p.toNat prev runs idx slot → uget s (sourceAt perm hn p hp).1 hsrc = prev →
      Inv (p.toNat + 1) prev runs idx (slot.uset (sourceAt perm hn p hp).1 (runs - 1).toUInt64 hss))
    (hne : ∀ (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
      (slot : Buffer UInt64) (hss : (sourceAt perm hn p hp).1.toNat < slot.size)
      (hsrc : (sourceAt perm hn p hp).1.toNat < size s),
      Inv p.toNat prev runs idx slot → ¬ uget s (sourceAt perm hn p hp).1 hsrc = prev →
      Inv (p.toNat + 1) (uget s (sourceAt perm hn p hp).1 hsrc) (runs + 1)
        (push idx (cast (uget s (sourceAt perm hn p hp).1 hsrc)))
        (slot.uset (sourceAt perm hn p hp).1 runs.toUInt64 hss))
    (hinit : ∀ (h0 : (0 : USize).toNat < n)
      (hss : (sourceAt perm hn 0 h0).1.toNat < (Buffer.replicate n (0 : UInt64)).size)
      (hsrc : (sourceAt perm hn 0 h0).1.toNat < size s),
      Inv 1 (uget s (sourceAt perm hn 0 h0).1 hsrc) 1
        (push (emptyWithCapacity n) (cast (uget s (sourceAt perm hn 0 h0).1 hsrc)))
        ((Buffer.replicate n (0 : UInt64)).uset (sourceAt perm hn 0 h0).1 0 hss))
    (hpos : 0 < n) :
    ∃ (prev : ι) (runs : USize), Inv n prev runs (runNumbers κ s hs perm hn).1
      (runNumbers κ s hs perm hn).2.1 := by
  have h0 : (0 : USize).toNat < n := by simpa using hpos
  unfold runNumbers
  simp only [h0, ↓reduceDIte]
  exact runLoop_inv s hs perm hn _ _ Inv heq hne (n - 1) _ _ _ _ _ _ (by simp) (by simp; omega)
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
    (perm : LookupMap n n) (hn : n < USize.size) (k : USize)
    (hk : k.toNat < size (ι := UInt64) (runNumbers κ s hs perm hn).2.1) :
    toNat (uget (ι := UInt64) (runNumbers κ s hs perm hn).2.1 k hk) <
      size (runNumbers κ s hs perm hn).1 := by
  have hsz : size (ι := UInt64) (runNumbers κ s hs perm hn).2.1 = n :=
    (runNumbers κ s hs perm hn).2.2
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · omega
  obtain ⟨_, runs, hidx, -, -, hslot⟩ := runNumbers_inv s hs perm hn (BoundInv (κ := κ))
    (fun p hp prev runs idx slot hss hsrc ⟨hidx, h1, hle, hslot⟩ _ => by
      refine ⟨hidx, h1, by omega, fun k hk => ?_⟩
      by_cases e : k = (sourceAt perm hn p hp).1.toNat
      · rw [get_uset_self _ _ _ _ _ _ e, toNat_toUInt64_sub_one _ h1]; omega
      · rw [get_uset_of_ne _ _ _ _ _ _ e]; exact hslot _ _)
    (fun p hp prev runs idx slot hss hsrc ⟨hidx, h1, hle, hslot⟩ _ => by
      have hr1 : (runs + 1).toNat = runs.toNat + 1 := USize.toNat_succ_of_lt runs (by omega)
      refine ⟨by rw [size_push, hidx, hr1], by omega, by omega, fun k hk => ?_⟩
      rw [hr1]
      by_cases e : k = (sourceAt perm hn p hp).1.toNat
      · rw [get_uset_self _ _ _ _ _ _ e, USize.toNat_toUInt64]; omega
      · rw [get_uset_of_ne _ _ _ _ _ _ e]; have := hslot k (by simpa using hk); omega)
    (fun h0 hss hsrc => by
      refine ⟨by rw [size_push, size_emptyWithCapacity]; simp, by simp, by simp, fun k hk => ?_⟩
      by_cases e : k = (sourceAt perm hn 0 h0).1.toNat
      · rw [get_uset_self _ _ _ _ _ _ e]; simp
      · rw [get_uset_of_ne _ _ _ _ _ _ e, Buffer.get_replicate]; simp)
    hpos
  rw [toNat_uget_uint64, hidx]
  exact hslot _ _

/-! ### The runs under a sort -/

/-- The result `(idx, slot)` of a run numbering of the keys `key`: the entries of `idx` are strictly
increasing (`lt_of_lt`), the entry of `idx` at the run `slot[k]` of every source position `k` is
`key k` (`slot_lt`, `key_slot`), and every entry of `idx` is a key (`exists_key`). So `idx` holds the
distinct keys in increasing order, each once, and `slot[k]` is the rank of `key k` among them
(`RunsOf.slot_eq_iff`). -/
structure RunsOf {κ : Type} [IndexInteger κ] (key : Fin n → Nat) (idx : Store κ) (slot : Buffer UInt64) :
    Prop where
  size_slot : size (ι := UInt64) slot = n
  size_le : size idx ≤ n
  lt_of_lt : ∀ (a b : USize) (ha : a.toNat < size idx) (hb : b.toNat < size idx),
    a.toNat < b.toNat → toNat (uget idx a ha) < toNat (uget idx b hb)
  slot_lt : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) slot),
    toNat (uget (ι := UInt64) slot k hk) < size idx
  key_slot : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) slot) (r : USize)
    (hr : r.toNat < size idx), toNat (uget (ι := UInt64) slot k hk) = r.toNat →
      toNat (uget idx r hr) = key ⟨k.toNat, size_slot ▸ hk⟩
  exists_key : ∀ (r : USize) (hr : r.toNat < size idx), ∃ k, toNat (uget idx r hr) = key k

/-- The run of the source position `k` is `r` exactly when entry `r` of `idx` is `key k`. -/
theorem RunsOf.slot_eq_iff {κ : Type} [IndexInteger κ] {key : Fin n → Nat} {idx : Store κ}
    {slot : Buffer UInt64} (h : RunsOf key idx slot) (hn : n < USize.size) (k : USize)
    (hk : k.toNat < size (ι := UInt64) slot) (r : USize) (hr : r.toNat < size idx) :
    toNat (uget (ι := UInt64) slot k hk) = r.toNat ↔
      key ⟨k.toNat, h.size_slot ▸ hk⟩ = toNat (uget idx r hr) := by
  constructor
  · intro e
    exact (h.key_slot k hk r hr e).symm
  · intro e
    have hv := h.slot_lt k hk
    have hle := h.size_le
    have hv' : (toNat (uget (ι := UInt64) slot k hk)).toUSize.toNat =
        toNat (uget (ι := UInt64) slot k hk) := USize.toNat_toUSize_of_lt _ (by omega)
    have h' := h.key_slot k hk _ (by rw [hv']; exact hv) hv'.symm
    rcases Nat.lt_trichotomy (toNat (uget (ι := UInt64) slot k hk)) r.toNat with c | c | c
    · have := h.lt_of_lt _ r (by rw [hv']; exact hv) hr (by rw [hv']; exact c)
      omega
    · exact c
    · have := h.lt_of_lt r _ hr (by rw [hv']; exact hv) (by rw [hv']; exact c)
      omega

/-- The entry at the sorted position `p` is the key of the source position `perm.get p`. -/
theorem toNat_uget_sourceAt (s : Store ι) (hs : size s = n) (perm : LookupMap n n)
    (hn : n < USize.size) (key : Fin n → Nat)
    (hkey : ∀ (k : USize) (hk : k.toNat < size s), key ⟨k.toNat, hs ▸ hk⟩ = toNat (uget s k hk))
    (p : USize) (hp : p.toNat < n) (hsrc : (sourceAt perm hn p hp).1.toNat < size s) :
    toNat (uget s (sourceAt perm hn p hp).1 hsrc) = key (perm.get ⟨p.toNat, hp⟩) := by
  rw [← hkey]
  congr 1
  exact Fin.ext (toNat_sourceAt perm hn p hp)

private theorem get_congr_index (b : Buffer UInt64) {i j : Nat} (e : i = j) (hi : i < b.size)
    (hj : j < b.size) : b.get i hi = b.get j hj := by
  subst e; rfl

/-- The invariant of `runLoop` along a sort `perm` of the keys `key`, before the sorted position `P`:
`idx` holds `runs ≥ 1` strictly increasing keys, the last one the key at the sorted position `P - 1`,
which is also `prev`; the slots of the sorted positions below `P` hold their runs; every entry of `idx`
is a key. -/
private structure RunState {κ : Type} [IndexInteger κ] (key : Fin n → Nat) (perm : LookupMap n n)
    (P : Nat) (prev : ι) (runs : USize) (idx : Store κ) (slot : Buffer UInt64) : Prop where
  size_idx : size idx = runs.toNat
  one_le : 1 ≤ runs.toNat
  runs_le : runs.toNat ≤ P
  prev_eq : ∀ Q : Fin n, Q.1 + 1 = P → toNat prev = key (perm.get Q)
  last_eq : ∀ Q : Fin n, Q.1 + 1 = P → ∀ (r : USize) (hr : r.toNat < size idx),
    r.toNat + 1 = size idx → toNat (uget idx r hr) = key (perm.get Q)
  lt_of_lt : ∀ (a b : USize) (ha : a.toNat < size idx) (hb : b.toNat < size idx),
    a.toNat < b.toNat → toNat (uget idx a ha) < toNat (uget idx b hb)
  slot_lt : ∀ Q : Fin n, Q.1 < P → ∀ (h : (perm.get Q).1 < slot.size),
    (slot.get (perm.get Q) h).toNat < size idx
  slot_key : ∀ Q : Fin n, Q.1 < P → ∀ (h : (perm.get Q).1 < slot.size) (r : USize)
    (hr : r.toNat < size idx), r.toNat = (slot.get (perm.get Q) h).toNat →
      toNat (uget idx r hr) = key (perm.get Q)
  exists_key : ∀ (r : USize) (hr : r.toNat < size idx), ∃ k, toNat (uget idx r hr) = key k

section Sorted

variable {κ : Type} [IndexInteger κ] (s : Store ι) (hs : size s = n) (perm : LookupMap n n)
  (hn : n < USize.size) (bound : Nat) (key : Fin n → Nat)
  (hkey : ∀ (k : USize) (hk : k.toNat < size s), key ⟨k.toNat, hs ▸ hk⟩ = toNat (uget s k hk))
  (hb : ∀ k, key k < bound) (hκ : ∀ x : ι, toNat x < bound → toNat (cast x : κ) = toNat x)
  (hσ : StableSortOf key perm.get)

include hkey hσ in
/-- A repeated entry keeps the invariant: its slot gets the last run. -/
private theorem runState_eq (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
    (slot : Buffer UInt64) (hss : (sourceAt perm hn p hp).1.toNat < slot.size)
    (hsrc : (sourceAt perm hn p hp).1.toNat < size s) (st : RunState key perm p.toNat prev runs idx slot)
    (he : uget s (sourceAt perm hn p hp).1 hsrc = prev) :
    RunState key perm (p.toNat + 1) prev runs idx
      (slot.uset (sourceAt perm hn p hp).1 (runs - 1).toUInt64 hss) := by
  have hy := toNat_uget_sourceAt s hs perm hn key hkey p hp hsrc
  have hsrcv := toNat_sourceAt perm hn p hp
  have h1 := st.one_le
  have hle := st.runs_le
  have hidx := st.size_idx
  have hprev := st.prev_eq ⟨p.toNat - 1, by omega⟩ (by simp; omega)
  have hyeq : key (perm.get ⟨p.toNat, hp⟩) = key (perm.get ⟨p.toNat - 1, by omega⟩) := by
    rw [← hy, he, hprev]
  have hne_src : ∀ Q : Fin n, Q.1 < p.toNat → (perm.get Q).1 ≠ (sourceAt perm hn p hp).1.toNat :=
    fun Q hQ e => by
      rw [hsrcv] at e
      have := congrArg Fin.val (hσ.injective (Fin.ext e))
      simp at this; omega
  have hval : ((runs - 1).toUInt64).toNat = size idx - 1 := by
    rw [toNat_toUInt64_sub_one _ h1, hidx]
  refine ⟨hidx, h1, by omega, fun Q hQ => ?_, fun Q hQ r hr hlast => ?_, st.lt_of_lt,
    fun Q hQ h => ?_, fun Q hQ h r hr hrv => ?_, st.exists_key⟩
  · have : Q = ⟨p.toNat, hp⟩ := Fin.ext (show Q.1 = p.toNat by omega)
    rw [this, hyeq, hprev]
  · have : Q = ⟨p.toNat, hp⟩ := Fin.ext (show Q.1 = p.toNat by omega)
    rw [this, hyeq]
    exact st.last_eq _ (by simp; omega) r hr hlast
  · by_cases e : Q.1 = p.toNat
    · have hQ' : Q = ⟨p.toNat, hp⟩ := Fin.ext e
      subst hQ'
      rw [get_uset_self _ _ _ _ _ _ hsrcv.symm, hval]
      omega
    · rw [get_uset_of_ne _ _ _ _ _ _ (hne_src Q (by omega))]
      exact st.slot_lt Q (by omega) _
  · by_cases e : Q.1 = p.toNat
    · have hQ' : Q = ⟨p.toNat, hp⟩ := Fin.ext e
      subst hQ'
      rw [get_uset_self _ _ _ _ _ _ hsrcv.symm, hval] at hrv
      rw [hyeq]
      exact st.last_eq _ (by simp; omega) r hr (by omega)
    · rw [get_uset_of_ne _ _ _ _ _ _ (hne_src Q (by omega))] at hrv
      exact st.slot_key Q (by omega) _ r hr hrv

include hkey hb hκ hσ in
/-- A new entry keeps the invariant: it is pushed as a new run, above the last one, and its slot gets
the new run. -/
private theorem runState_ne (p : USize) (hp : p.toNat < n) (prev : ι) (runs : USize) (idx : Store κ)
    (slot : Buffer UInt64) (hss : (sourceAt perm hn p hp).1.toNat < slot.size)
    (hsrc : (sourceAt perm hn p hp).1.toNat < size s) (st : RunState key perm p.toNat prev runs idx slot)
    (he : ¬ uget s (sourceAt perm hn p hp).1 hsrc = prev) :
    RunState key perm (p.toNat + 1) (uget s (sourceAt perm hn p hp).1 hsrc) (runs + 1)
      (push idx (cast (uget s (sourceAt perm hn p hp).1 hsrc)))
      (slot.uset (sourceAt perm hn p hp).1 runs.toUInt64 hss) := by
  have hy := toNat_uget_sourceAt s hs perm hn key hkey p hp hsrc
  have hsrcv := toNat_sourceAt perm hn p hp
  have h1 := st.one_le
  have hle := st.runs_le
  have hidx := st.size_idx
  have hprev := st.prev_eq ⟨p.toNat - 1, by omega⟩ (by simp; omega)
  have hlt : key (perm.get ⟨p.toNat - 1, by omega⟩) < key (perm.get ⟨p.toNat, hp⟩) := by
    have hm := hσ.monotone ⟨p.toNat - 1, by omega⟩ ⟨p.toNat, hp⟩ (Fin.mk_le_mk.mpr (by omega))
    have hne : toNat (uget s (sourceAt perm hn p hp).1 hsrc) ≠ toNat prev :=
      fun h => he ((toNat_inj _ _).1 h)
    omega
  have hcast : toNat (cast (uget s (sourceAt perm hn p hp).1 hsrc) : κ) =
      key (perm.get ⟨p.toNat, hp⟩) := by
    rw [hκ _ (by rw [hy]; exact hb _), hy]
  have hne_src : ∀ Q : Fin n, Q.1 < p.toNat → (perm.get Q).1 ≠ (sourceAt perm hn p hp).1.toNat :=
    fun Q hQ e => by
      rw [hsrcv] at e
      have := congrArg Fin.val (hσ.injective (Fin.ext e))
      simp at this; omega
  have hr1 : (runs + 1).toNat = runs.toNat + 1 := USize.toNat_succ_of_lt runs (by omega)
  have hsize : size (push idx (cast (uget s (sourceAt perm hn p hp).1 hsrc) : κ)) = size idx + 1 :=
    size_push _ _
  -- the reads of the pushed store
  have hold : ∀ (r : USize) (hr : r.toNat < size (push idx (cast (uget s (sourceAt perm hn p hp).1 hsrc) : κ)))
      (h : r.toNat < size idx), toNat (uget (push idx _) r hr) = toNat (uget idx r h) :=
    fun r hr h => toNat_uget_push_lt _ _ r hr h
  have hnew : ∀ (r : USize) (hr : r.toNat < size (push idx (cast (uget s (sourceAt perm hn p hp).1 hsrc) : κ))),
      r.toNat = size idx → toNat (uget (push idx _) r hr) = key (perm.get ⟨p.toNat, hp⟩) :=
    fun r hr h => by rw [toNat_uget_push_size _ _ r hr h, hcast]
  -- every old entry is at most the last one
  have hle_last : ∀ (a : USize) (ha : a.toNat < size idx),
      toNat (uget idx a ha) ≤ key (perm.get ⟨p.toNat - 1, by omega⟩) := by
    intro a ha
    have hlu : (size idx - 1).toUSize.toNat = size idx - 1 := USize.toNat_toUSize_of_lt _ (by omega)
    rcases Nat.lt_or_ge a.toNat (size idx - 1) with c | c
    · have := st.lt_of_lt a (size idx - 1).toUSize ha (by omega) (by omega)
      rw [st.last_eq ⟨p.toNat - 1, by omega⟩ (by simp; omega) (size idx - 1).toUSize (by omega)
        (by omega)] at this
      omega
    · rw [st.last_eq ⟨p.toNat - 1, by omega⟩ (by simp; omega) a ha (by omega)]
  refine ⟨by rw [hsize, hidx, hr1], by omega, by omega, fun Q hQ => ?_, fun Q hQ r hr hlast => ?_,
    fun a b ha hb' hab => ?_, fun Q hQ h => ?_, fun Q hQ h r hr hrv => ?_, fun r hr => ?_⟩
  · have : Q = ⟨p.toNat, hp⟩ := Fin.ext (show Q.1 = p.toNat by omega)
    rw [this, hy]
  · have : Q = ⟨p.toNat, hp⟩ := Fin.ext (show Q.1 = p.toNat by omega)
    rw [this]
    exact hnew r hr (by omega)
  · by_cases hb2 : b.toNat < size idx
    · rw [hold a ha (by omega), hold b hb' hb2]
      exact st.lt_of_lt a b _ _ hab
    · rw [hold a ha (by omega), hnew b hb' (by omega)]
      have := hle_last a (by omega)
      omega
  · rw [hsize]
    by_cases e : Q.1 = p.toNat
    · have hQ' : Q = ⟨p.toNat, hp⟩ := Fin.ext e
      subst hQ'
      rw [get_uset_self _ _ _ _ _ _ hsrcv.symm, USize.toNat_toUInt64]
      omega
    · rw [get_uset_of_ne _ _ _ _ _ _ (hne_src Q (by omega))]
      have := st.slot_lt Q (by omega) (by simpa using h)
      omega
  · by_cases e : Q.1 = p.toNat
    · have hQ' : Q = ⟨p.toNat, hp⟩ := Fin.ext e
      subst hQ'
      rw [get_uset_self _ _ _ _ _ _ hsrcv.symm, USize.toNat_toUInt64] at hrv
      exact hnew r hr (by omega)
    · rw [get_uset_of_ne _ _ _ _ _ _ (hne_src Q (by omega))] at hrv
      have := st.slot_lt Q (by omega) (by simpa using h)
      rw [hold r hr (by omega)]
      exact st.slot_key Q (by omega) _ r _ hrv
  · by_cases hr2 : r.toNat < size idx
    · rw [hold r hr hr2]
      exact st.exists_key r hr2
    · exact ⟨_, hnew r hr (by omega)⟩

include hkey hb hκ in
/-- The invariant after the first sorted position. -/
private theorem runState_init (h0 : (0 : USize).toNat < n)
    (hss : (sourceAt perm hn 0 h0).1.toNat < (Buffer.replicate n (0 : UInt64)).size)
    (hsrc : (sourceAt perm hn 0 h0).1.toNat < size s) :
    RunState key perm 1 (uget s (sourceAt perm hn 0 h0).1 hsrc) 1
      (push (emptyWithCapacity n) (cast (uget s (sourceAt perm hn 0 h0).1 hsrc) : κ))
      ((Buffer.replicate n (0 : UInt64)).uset (sourceAt perm hn 0 h0).1 0 hss) := by
  have hy := toNat_uget_sourceAt s hs perm hn key hkey 0 h0 hsrc
  have hsrcv := toNat_sourceAt perm hn 0 h0
  have hcast : toNat (cast (uget s (sourceAt perm hn 0 h0).1 hsrc) : κ) =
      key (perm.get ⟨(0 : USize).toNat, h0⟩) := by
    rw [hκ _ (by rw [hy]; exact hb _), hy]
  have hsize : size (push (emptyWithCapacity n) (cast (uget s (sourceAt perm hn 0 h0).1 hsrc) : κ)) = 1 := by
    rw [size_push, size_emptyWithCapacity]
  have hread : ∀ (r : USize) (hr : r.toNat < size (push (emptyWithCapacity n)
      (cast (uget s (sourceAt perm hn 0 h0).1 hsrc) : κ))),
      toNat (uget (push (emptyWithCapacity n) _) r hr) = key (perm.get ⟨(0 : USize).toNat, h0⟩) :=
    fun r hr => by
      rw [toNat_uget_push_size _ _ r hr (by rw [size_emptyWithCapacity]; omega), hcast]
  have hQ0 : ∀ Q : Fin n, Q.1 < 1 → Q = ⟨(0 : USize).toNat, h0⟩ := fun Q hQ => Fin.ext (by simp; omega)
  refine ⟨by rw [hsize]; simp, by simp, by simp, fun Q hQ => ?_, fun Q hQ r hr _ => ?_,
    fun a b ha hb' hab => by omega, fun Q hQ h => ?_, fun Q hQ h r hr _ => ?_,
    fun r hr => ⟨_, hread r hr⟩⟩
  · rw [hQ0 Q (by omega), hy]
  · rw [hQ0 Q (by omega)]; exact hread r hr
  · rw [hsize, get_uset_self _ _ _ _ _ _ (by rw [hQ0 Q hQ, ← hsrcv])]; simp
  · rw [hQ0 Q hQ]; exact hread r hr

include hkey hb hκ hσ in
/-- The run numbering along a stable sort `perm` of the keys `key` (the entries of `s`, `hkey`, all below
`bound`, `hb`), into a store of `κ` that holds them (`hκ`): the distinct keys in increasing order and the
run of every source position. -/
theorem runNumbers_spec :
    RunsOf key (runNumbers κ s hs perm hn).1 (runNumbers κ s hs perm hn).2.1 := by
  have hsz : size (ι := UInt64) (runNumbers κ s hs perm hn).2.1 = n := (runNumbers κ s hs perm hn).2.2
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hidx : size (runNumbers κ s hs perm hn).1 = 0 := by
      have h0' : ¬ (0 : USize).toNat < n := by simp; omega
      unfold runNumbers
      simp only [h0', ↓reduceDIte]
      exact size_emptyWithCapacity 0
    exact ⟨hsz, by omega, fun _ _ ha _ _ => by omega, fun _ hk => by omega,
      fun _ hk _ _ _ => by omega, fun _ hr => by omega⟩
  obtain ⟨_, runs, st⟩ := runNumbers_inv s hs perm hn (RunState (κ := κ) key perm)
    (runState_eq s hs perm hn key hkey hσ) (runState_ne s hs perm hn bound key hkey hb hκ hσ)
    (runState_init s hs perm hn bound key hkey hb hκ) hpos
  have hpre : ∀ (k : USize) (hk : k.toNat < size (ι := UInt64) (runNumbers κ s hs perm hn).2.1),
      ∃ Q : Fin n, (perm.get Q).1 = k.toNat := fun k hk => by
    obtain ⟨Q, hQ⟩ := hσ.surjective ⟨k.toNat, by omega⟩
    exact ⟨Q, by rw [hQ]⟩
  refine ⟨hsz, by have := st.runs_le; have := st.size_idx; omega, st.lt_of_lt, fun k hk => ?_,
    fun k hk r hr hrv => ?_, st.exists_key⟩
  · obtain ⟨Q, hQ⟩ := hpre k hk
    rw [toNat_uget_uint64, get_congr_index _ hQ.symm _ (by rw [hQ]; exact hk)]
    exact st.slot_lt Q Q.2 _
  · obtain ⟨Q, hQ⟩ := hpre k hk
    rw [toNat_uget_uint64, get_congr_index _ hQ.symm _ (by rw [hQ]; exact hk)] at hrv
    rw [st.slot_key Q Q.2 _ r hr hrv.symm]
    congr 1
    exact Fin.ext hQ

end Sorted

end CooTensor.Internal

end NumLean
