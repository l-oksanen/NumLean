/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.Kernels
public import NumLean.Storage.Internal.IndexArray.Formula

/-!
# What the loops of `IndexArray` compute

The theorems about `Kernels.lean`: on a store linked to the array (`hx : Quot.mk _ (wrap s h) = x`) with
`n < USize.size`, each kernel is the cold formula of its operation (`Formula.lean`): `foldlKernel_eq`,
`mapKernel_eq` with `mapKernel32_eq`, `mapKernel64_eq` and `mapKernelNat_eq`, `boundedKernel_eq`, `sortedKernel_eq`,
`offsetsValidKernel_eq` and `findSortedKernel_eq`. The obligation `hk` of `withStorage` is each of them, and
`Dispatch.lean` uses them. The bisection on `USize` positions is `lowerBound` on the values of the entries
(`toNat_midpoint`, `toNat_lowerBoundLoop`), and `searchSorted`, the search with a sentinel that the element reads
use, is `findSortedFn` (`toNat_pickSorted`, `toNat_searchSorted`).
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

open IndexInteger

variable {n : Nat}

/-- The kernel on a store linked to `x` is the formula: it folds the entries `entry x i` from left to
right. -/
theorem foldlKernel_eq {β : Type} {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n)))
    (s : Store ι) (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x)
    (f : β → Nat → β) (init : β) : foldlKernel s f init = foldlFormula x f init := by
  have hs : size s < USize.size := h ▸ hn
  unfold foldlKernel foldlFormula
  rw [foldRange_full_eq_foldl s hs, Fin.foldl_eq_foldl_finRange]
  subst h
  congr 1
  funext acc k
  rw [toNat_uget_eq_entry hx]
  congr 3
  exact USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hs)

/-- Entry `i` of `mapKernel κ s h f` is `f` of entry `i` of `s`, when `κ` represents the values below
`bound` and `f` stays below it. -/
theorem mapKernel_get {κ ι : Type} [IndexInteger κ] [IndexInteger ι] (s : Store ι) (h : size s = n)
    (hn : n < USize.size) (f : Nat → Nat) (bound : Nat)
    (hκ : ∀ v, v < bound → toNat (ofNat v : κ) = v) (hf : ∀ i : Fin n, f ((wrap s h).get i) < bound)
    (i : Fin n) : (mapKernel κ s h f).get i = f ((wrap s h).get i) := by
  have e := get_wrap_eq_toNat_uget s h hn i
  unfold mapKernel
  rw [get_wrap_eq_toNat_uget _ _ hn i, uget_map, e]
  exact hκ _ (by rw [← e]; exact hf i)

/-- The kernel on a store linked to `x` is the formula, as arrays (the entries agree): `κ` represents the
values below `bound`. -/
theorem mapKernel_eq {κ ι : Type} [IndexInteger κ] [IndexInteger ι] {bound : Nat}
    (hκ : ∀ v, v < bound → toNat (ofNat v : κ) = v) (x : Quot (Storage.Equiv (n := n)))
    (s : Store ι) (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x)
    (f : Nat → Nat) (hb : ∀ i : Fin n, f (entry x i) < bound) :
    (Quot.mk _ (mapKernel κ s h f) : Quot (Storage.Equiv (n := n))) = mapFormula bound f x hb :=
  Quot.sound fun i => by
    rw [mapKernel_get s h hn f bound hκ (fun i => by rw [get_wrap_eq_entry hx]; exact hb i),
      Storage.get_ofFn, get_wrap_eq_entry hx]

/-- The kernels into 32-bit words, 64-bit words and `Nat`s on a store linked to `x` are the formula, when
`bound` is at most the threshold of the output type. -/
theorem mapKernel32_eq {ι : Type} [IndexInteger ι] {bound : Nat} (hb : bound ≤ 2 ^ 31)
    (x : Quot (Storage.Equiv (n := n))) (s : Store ι) (h : size s = n) (hn : n < USize.size)
    (hx : Quot.mk _ (wrap s h) = x) (f : Nat → Nat) (hf : ∀ i : Fin n, f (entry x i) < bound) :
    mapKernel32 s h f = mapFormula bound f x hf :=
  mapKernel_eq (κ := UInt32) (fun v hv => toNat_ofNat v (by omega)) x s h hn hx f hf

theorem mapKernel64_eq {ι : Type} [IndexInteger ι] {bound : Nat} (hb : bound ≤ 2 ^ 63)
    (x : Quot (Storage.Equiv (n := n))) (s : Store ι) (h : size s = n) (hn : n < USize.size)
    (hx : Quot.mk _ (wrap s h) = x) (f : Nat → Nat) (hf : ∀ i : Fin n, f (entry x i) < bound) :
    mapKernel64 s h f = mapFormula bound f x hf :=
  mapKernel_eq (κ := UInt64) (fun v hv => toNat_ofNat_uint64 v (by omega)) x s h hn hx f hf

theorem mapKernelNat_eq {ι : Type} [IndexInteger ι] {bound : Nat}
    (x : Quot (Storage.Equiv (n := n))) (s : Store ι) (h : size s = n) (hn : n < USize.size)
    (hx : Quot.mk _ (wrap s h) = x) (f : Nat → Nat) (hf : ∀ i : Fin n, f (entry x i) < bound) :
    mapKernelNat s h f = mapFormula bound f x hf :=
  mapKernel_eq (κ := Nat) (fun v _ => toNat_ofNat_nat v) x s h hn hx f hf

/-- The kernel on a store linked to `x` is the formula. -/
theorem boundedKernel_eq {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n))) (s : Store ι)
    (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x) (m : Nat) :
    boundedKernel s m = boundedFormula x m := by
  have hs : size s < USize.size := h ▸ hn
  have he := entry_eq_toNat_uget hx hn
  subst h
  unfold boundedKernel boundedFormula
  apply Bool.eq_iff_iff.mpr
  rw [Nat.all_eq_true_iff_forall_fin (fun i : Fin (size s) => entry x i < m)]
  by_cases hm : toNat (ofNat m : ι) = m
  · simp only [hm, ↓reduceIte]
    rw [allRcoNative_eq_true]
    constructor
    · intro hall i
      have hi : i.1.toUSize ∈ ((0 : USize)...usize s) := by
        rw [Std.Rco.mem_iff]
        refine ⟨USize.zero_le, USize.lt_iff_toNat_lt.mpr ?_⟩
        rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans i.2 hs), toNat_usize s hs]
        exact i.2
      have := hall _ hi
      rw [decide_eq_true_eq, lt_iff_toNat_lt, hm] at this
      rw [he i]
      exact this
    · intro hall a ha
      have ha' := USize.lt_iff_toNat_lt.mp (Std.Rco.mem_iff.mp ha).2
      rw [toNat_usize s hs] at ha'
      rw [decide_eq_true_eq, lt_iff_toNat_lt, hm]
      have := hall ⟨a.toNat, ha'⟩
      rw [he] at this
      have hjj : a.toNat.toUSize = a :=
        USize.toNat_inj.mp (USize.toNat_toUSize_of_lt _ a.toNat_lt_size)
      rw [uget_congr s hjj _ _] at this
      exact this
  · simp only [hm, ↓reduceIte, true_iff]
    intro i
    rw [he i]
    exact toNat_lt_of_toNat_ofNat_ne _ _ hm

/-- The kernel on a store linked to `x` is the formula. -/
theorem sortedKernel_eq {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n))) (s : Store ι)
    (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x) (start stop : Nat) :
    sortedKernel s start stop = sortedFormula x start stop := by
  have hs : size s < USize.size := h ▸ hn
  have he := entry_eq_toNat_uget hx hn
  subst h
  unfold sortedKernel sortedFormula adjacentIncreasing
  apply Bool.eq_iff_iff.mpr
  rw [Nat.all_eq_true_iff_forall_fin (fun i : Fin (size s - 1) =>
    start ≤ i.1 → i.1 + 1 < stop → entry x ⟨i.1, by omega⟩ < entry x ⟨i.1 + 1, by omega⟩)]
  by_cases hc : start + 1 < min stop (size s)
  · have h1 : start.toUSize.toNat = start := USize.toNat_toUSize_of_lt _ (by omega)
    have h2 : (min stop (size s)).toUSize.toNat = min stop (size s) :=
      USize.toNat_toUSize_of_lt _ (by omega)
    simp only [hc, ↓reduceIte]
    rw [allAdjacent_eq_true_iff]
    constructor
    · intro hall i hsi hi
      have := hall i (by rw [h2]; omega) (by rw [h1]; exact hsi)
      rw [decide_eq_true_eq, lt_iff_toNat_lt] at this
      have e1 := he ⟨i.1, by omega⟩
      have e2 := he ⟨i.1 + 1, by omega⟩
      rw [e1, e2]
      exact this
    · intro hall j hj hsj
      rw [h2] at hj
      rw [h1] at hsj
      rw [decide_eq_true_eq, lt_iff_toNat_lt]
      have := hall ⟨j, by omega⟩ hsj (by show j + 1 < stop; omega)
      rw [he ⟨j, by omega⟩, he ⟨j + 1, by omega⟩] at this
      exact this
  · simp only [hc, ↓reduceIte, true_iff]
    intro i hsi hi
    omega

/-- The kernel on a store linked to `x` is the formula. -/
theorem offsetsValidKernel_eq {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n)))
    (s : Store ι) (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x)
    (nValues : Nat) : offsetsValidKernel s nValues = offsetsFormula x nValues := by
  have hs : size s < USize.size := h ▸ hn
  have he := entry_eq_toNat_uget hx hn
  subst h
  unfold offsetsFormula
  apply Bool.eq_iff_iff.mpr
  rw [offsetsValidCheck_eq_true_iff]
  unfold offsetsValidKernel
  by_cases h0 : 0 < size s
  · have e0 : toNat (uget s 0 (by simpa using h0)) = entry x ⟨0, h0⟩ := by
      rw [he ⟨0, h0⟩]
      exact congrArg toNat (uget_congr s (USize.toNat_inj.mp (by simp)) _ _)
    simp only [h0, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, e0]
    by_cases hm : toNat (ofNat nValues : ι) = nValues
    · simp only [hm, ↓reduceIte]
      rw [allAdjacent_full_eq_true_iff s hs]
      constructor
      · rintro ⟨hz, hall⟩
        refine ⟨trivial, hz, fun i hi => ?_, fun i => ?_⟩
        · have := hall i hi
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, le_iff_toNat_le (ι := ι),
            le_iff_toNat_le (ι := ι), hm, ← he ⟨i, by omega⟩, ← he ⟨i + 1, hi⟩] at this
          exact this.1
        · rcases i with ⟨i, hi⟩
          rcases i with _ | i
          · show entry x ⟨0, hi⟩ ≤ nValues
            rw [hz]; exact Nat.zero_le _
          · have := hall i hi
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, le_iff_toNat_le (ι := ι),
              le_iff_toNat_le (ι := ι), hm, ← he ⟨i, by omega⟩, ← he ⟨i + 1, hi⟩] at this
            exact this.2
      · rintro ⟨_, hz, hmono, hle⟩
        refine ⟨hz, fun j hj => ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, le_iff_toNat_le (ι := ι),
          le_iff_toNat_le (ι := ι), hm, ← he ⟨j, by omega⟩, ← he ⟨j + 1, hj⟩]
        exact ⟨hmono j hj, hle ⟨j + 1, hj⟩⟩
    · simp only [hm, ↓reduceIte]
      rw [allAdjacent_full_eq_true_iff s hs]
      constructor
      · rintro ⟨hz, hall⟩
        refine ⟨trivial, hz, fun i hi => ?_, fun i => ?_⟩
        · have := hall i hi
          rw [decide_eq_true_eq, le_iff_toNat_le (ι := ι), ← he ⟨i, by omega⟩, ← he ⟨i + 1, hi⟩] at this
          exact this
        · rw [he i]
          exact Nat.le_of_lt (toNat_lt_of_toNat_ofNat_ne _ _ hm)
      · rintro ⟨_, hz, hmono, _⟩
        refine ⟨hz, fun j hj => ?_⟩
        rw [decide_eq_true_eq, le_iff_toNat_le (ι := ι), ← he ⟨j, by omega⟩, ← he ⟨j + 1, hj⟩]
        exact hmono j hj
  · simp only [h0, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rintro ⟨h', _⟩
    exact h'.elim

theorem toNat_two_usize : (2 : USize).toNat = 2 := by
  rw [USize.toNat_ofNat]
  rcases System.Platform.numBits_eq with h | h <;> rw [h]

/-- The midpoint `lo + (hi - lo) / 2` of `lo < hi` on `USize`s, without wrap-around. -/
theorem toNat_midpoint (lo hi : USize) (h : lo < hi) :
    (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := hi.toNat_lt_size
  have h3 : (hi - lo).toNat = hi.toNat - lo.toNat := USize.toNat_sub_of_le _ _ (USize.le_of_lt h)
  rw [USize.toNat_add, USize.toNat_div, h3, toNat_two_usize]
  have : lo.toNat + (hi.toNat - lo.toNat) / 2 < USize.size := by omega
  rw [USize.size] at this
  exact Nat.mod_eq_of_lt this

/-- The bisection on `USize` positions is `lowerBound` on the values of the entries: for a test `below`
that is `toNat e < w` on the entries `e` of the store, and a function `g` that is the value of the entry
at every position of the store, the loop ends at the position `lowerBound g w lo hi`. No hypothesis of
order on the entries, and none on `below` away from the entries of the store. -/
theorem toNat_lowerBoundLoop {ι : Type} [IndexInteger ι] (s : Store ι) (below : ι → Bool) (w : Nat)
    (hb : ∀ (k : USize) (hk : k.toNat < size s), below (uget s k hk) = decide (toNat (uget s k hk) < w))
    (g : Nat → Nat)
    (hg : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) = g k.toNat)
    (lo hi : USize) (h : hi.toNat ≤ size s) :
    (lowerBoundLoop s below lo hi h).toNat = lowerBound g w lo.toNat hi.toNat := by
  rw [lowerBoundLoop, lowerBound]
  by_cases hlt : lo < hi
  · have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have hmid := toNat_midpoint lo hi hlt
    have hmh : lo + (hi - lo) / 2 < hi := USize.lt_iff_toNat_lt.mpr (by omega)
    have hm1 := USize.toNat_add_one_of_lt hmh
    simp only [hlt, ↓reduceDIte, hlt', ↓reduceIte]
    rw [hb, hg, hmid]
    by_cases hc : g (lo.toNat + (hi.toNat - lo.toNat) / 2) < w
    · simp only [hc, decide_true, ↓reduceIte]
      rw [toNat_lowerBoundLoop s below w hb g hg, hm1, hmid]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [toNat_lowerBoundLoop s below w hb g hg, hmid]
  · have hlt' : ¬ lo.toNat < hi.toNat := fun hh => hlt (USize.lt_iff_toNat_lt.mpr hh)
    simp only [hlt, ↓reduceDIte, hlt', ↓reduceIte]
termination_by hi.toNat - lo.toNat
decreasing_by
  · have := USize.lt_iff_toNat_lt.mp hlt
    have := toNat_midpoint lo hi hlt
    have hmh : lo + (hi - lo) / 2 < hi := USize.lt_iff_toNat_lt.mpr (by omega)
    have := USize.toNat_add_one_of_lt hmh
    omega
  · have := USize.lt_iff_toNat_lt.mp hlt
    have := toNat_midpoint lo hi hlt
    omega

/-- The last step of `searchSorted`, at the lower bound `r` of a range ending at `hi = stop`: `r` if it is in
the range and its entry is `v`, the sentinel `nx = n` otherwise, which is `pickAt` on the entries. The entries
must be below `USize.size` (`hb`), so that comparing them as `USize`s compares their values. -/
theorem toNat_pickSorted {ι : Type} [IndexInteger ι] {x : Quot (Storage.Equiv (n := n))} {s : Store ι}
    {h : size s = n} (hx : Quot.mk _ (wrap s h) = x) (hb : ∀ i : Fin n, entry x i < USize.size)
    {nx : USize} (hnx : nx.toNat = n) {hi : USize} (hhi : hi.toNat ≤ size s) {stop : Nat}
    (hstop : hi.toNat = stop) (r v : USize) :
    (if hr : r < hi then
        if toUSize (uget s r (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hhi)) = v then r
        else nx
      else nx).toNat =
      match pickAt n stop (entry x) v.toNat r.toNat with
      | some k => k.1
      | none => n := by
  unfold pickAt
  by_cases hlt : r < hi
  · have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have hrs : r.toNat < size s := by omega
    have hrn : r.toNat < min stop n := by omega
    have hval : (toUSize (uget s r hrs)).toNat = entry x ⟨r.toNat, by omega⟩ := by
      rw [toNat_toUSize _ (toNat_uget_lt_of_entry_lt hx hb r hrs), toNat_uget_eq_entry hx]
    simp only [hlt, ↓reduceDIte, hrn]
    by_cases hv : toUSize (uget s r hrs) = v
    · have hv' : entry x ⟨r.toNat, by omega⟩ = v.toNat := by rw [← hval, hv]
      simp only [hv, ↓reduceIte, hv']
    · have hv' : ¬ entry x ⟨r.toNat, by omega⟩ = v.toNat := fun h =>
        hv (USize.toNat_inj.mp (by rw [hval, h]))
      simp only [hv, ↓reduceIte, hv', hnx]
  · have hrn : ¬ r.toNat < min stop n := fun h => hlt (USize.lt_iff_toNat_lt.mpr (by omega))
    simp only [hlt, ↓reduceDIte, hrn, hnx]

/-- **The search with a sentinel.** On a store linked to `x` (`hx`) whose entries are below `USize.size`
(`hb`), with the sentinel `nx = n`, `searchSorted` on `lo ≤ k < hi` answers the position that
`findSortedFn n lo hi (entry x) v` finds, or `n` if it finds none. -/
theorem toNat_searchSorted {ι : Type} [IndexInteger ι] {x : Quot (Storage.Equiv (n := n))} {s : Store ι}
    {h : size s = n} (hx : Quot.mk _ (wrap s h) = x) (hb : ∀ i : Fin n, entry x i < USize.size)
    {nx : USize} (hnx : nx.toNat = n) (lo hi : USize) (hhi : hi.toNat ≤ size s) (v : USize) :
    (searchSorted s nx lo hi hhi v).toNat =
      match findSortedFn n lo.toNat hi.toNat (entry x) v.toNat with
      | some k => k.1
      | none => n := by
  have hentry : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) =
      (fun k => if h : k < n then entry x ⟨k, h⟩ else 0) k.toNat := by
    intro k hk
    rw [toNat_uget_eq_entry hx]
    simp only [show k.toNat < n by omega, ↓reduceDIte]
  have hbelow : ∀ (k : USize) (hk : k.toNat < size s),
      decide (toUSize (uget s k hk) < v) = decide (toNat (uget s k hk) < v.toNat) := by
    intro k hk
    rw [decide_eq_decide, USize.lt_iff_toNat_lt,
      toNat_toUSize _ (toNat_uget_lt_of_entry_lt hx hb k hk)]
  have hr := toNat_lowerBoundLoop s (fun e => decide (toUSize e < v)) v.toNat hbelow
    (fun k => if h : k < n then entry x ⟨k, h⟩ else 0) hentry lo hi hhi
  have hmin : min hi.toNat n = hi.toNat := Nat.min_eq_left (h ▸ hhi)
  unfold findSortedFn
  rw [hmin, ← hr]
  exact toNat_pickSorted hx hb hnx hhi rfl _ v

/-- The kernel on a store linked to `x` is the formula, on every input, sorted or not: the `USize`
positions are exact below `USize.size`, the bisection is `lowerBound` (`toNat_lowerBoundLoop`), a value
beyond the entry type is above every entry, so both sides find nothing, and the final read compares as
the values do. -/
theorem findSortedKernel_eq {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n)))
    (s : Store ι) (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x)
    (start stop v : Nat) :
    findSortedKernel s h start stop v = findSortedFormula x start stop v := by
  have hs : size s < USize.size := h ▸ hn
  have hentry : ∀ (k : USize) (hk : k.toNat < size s),
      toNat (uget s k hk) = (fun k => if h : k < n then entry x ⟨k, h⟩ else 0) k.toNat := by
    intro k hk
    rw [toNat_uget_eq_entry hx]
    simp only [show k.toNat < n by omega, ↓reduceDIte]
  unfold findSortedKernel findSortedFormula findSortedFn
  generalize hg : (fun k => if h : k < n then entry x ⟨k, h⟩ else 0) = g at hentry
  subst h
  by_cases hc : start < min stop (size s) ∧ toNat (ofNat v : ι) = v
  · obtain ⟨hst, hv⟩ := hc
    have h1 : start.toUSize.toNat = start := USize.toNat_toUSize_of_lt _ (by omega)
    have h2 : (min stop (size s)).toUSize.toNat = min stop (size s) := USize.toNat_toUSize_of_lt _ (by omega)
    simp only [hst, hv, and_self, ↓reduceIte]
    have hr := toNat_lowerBoundLoop s (fun e => decide (e < (ofNat v : ι))) v
      (fun _ _ => by rw [decide_eq_decide, lt_iff_toNat_lt, hv]) g hentry start.toUSize
      (min stop (size s)).toUSize
      (by rw [h2]; exact Nat.min_le_right _ _)
    rw [h1] at hr
    replace hr := hr.trans (congrArg (lowerBound g v start) h2)
    rw [← hr]
    unfold pickAt
    split
    · rename_i hlt
      rw [USize.lt_iff_toNat_lt, h2] at hlt
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      split
      · rename_i heq
        rw [ite_eq_left_of_eq_true _ _ (eq_true ?_)]
        rw [← toNat_uget_eq_entry hx _ (by omega), heq, hv]
      · rename_i hne
        rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
        intro hev
        apply hne
        rw [← toNat_inj, toNat_uget_eq_entry hx, hv]
        exact hev
    · rename_i hlt
      rw [USize.lt_iff_toNat_lt, h2] at hlt
      rw [dite_eq_right_of_eq_false (eq_false hlt)]
  · simp only [hc, ↓reduceIte]
    by_cases hst : start < min stop (size s)
    · -- `v` is beyond the entry type: every entry is below it, and the bisection ends at the end
      have hv : toNat (ofNat v : ι) ≠ v := fun hv => hc ⟨hst, hv⟩
      have hall : ∀ k, start ≤ k → k < min stop (size s) → g k < v := by
        intro k _ hk
        have hk' : k.toUSize.toNat < size s := by
          rw [USize.toNat_toUSize_of_lt _ (by omega)]; omega
        have := hentry k.toUSize hk'
        rw [USize.toNat_toUSize_of_lt _ (by omega)] at this
        rw [← this]
        exact toNat_lt_of_toNat_ofNat_ne _ _ hv
      rw [lowerBound_eq_of_forall_lt g v start _ (by omega) hall]
      unfold pickAt
      simp
    · rw [lowerBound_of_le g v start _ (by omega)]
      unfold pickAt
      simp only [hst, ↓reduceDIte]

end IndexArray.Internal

end NumLean
