/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.WithStorage
public import Batteries.Data.Fin.Fold
public import NumLean.Mathlib.Data.Nat.All
public import NumLean.Mathlib.Data.Nat.Chain

/-!
# The formulas of the `IndexArray` operations

The meaning of `foldl`, `map`, `isBounded`, `isSorted`, `isOffsetsValid` and `findSorted`
(`NumLean/Storage/IndexArray.lean`), stated on the representation `Quot (Storage.Equiv)` and `entry`, never on
`IndexArray`, because `IndexArray.lean` imports this file. Each operation has a cold `@[noinline]` formula
`…Formula`, the one branch of the size rule (`Storage/Internal/IndexArray/WithStorage.lean`) that runs only for an
array of `USize.size` entries or more. Its kernel (`Kernels.lean`) is proved equal to it in `KernelsSpec.lean`, and
`Dispatch.lean` has the operations.

* The facts behind `IndexArray.Sorted` and `IndexArray.OffsetsValid`, stated for a function `g` of the positions:
  strictly increasing on `start ≤ k < stop` is `g k < g (k + 1)` for the neighbours in the range, decided by the
  `Nat.all` loop `adjacentIncreasing`; `offsetsValidCheck` decides the pointer conditions. They are the meaning of
  `isSorted` and `isOffsetsValid`.
* The binary search on a position range: the lower bound of a value by bisection (`lowerBound`), and the entry search
  `findSortedFn` built on it, the meaning of `findSorted`.
* The six formulas `foldlFormula`, `mapFormula`, `boundedFormula`, `sortedFormula`, `offsetsFormula`,
  `findSortedFormula`.
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

open IndexInteger

variable {n : Nat}

/-! ## `Sorted` and `OffsetsValid` on positions

Strictly increasing on the positions `start ≤ k < stop` is the same as `g k < g (k + 1)` for the neighbouring
positions in the range; they are the formulas of the checks `isSorted` and `isOffsetsValid`. -/

/-- The neighbours `k`, `k + 1` of the positions `start ≤ k`, `k + 1 < stop` of `g` are strictly
increasing, as a loop over the `n - 1` neighbouring pairs. -/
def adjacentIncreasing (n start stop : Nat) (g : Fin n → Nat) : Bool :=
  Nat.all (n - 1) fun i hi =>
    decide (start ≤ i → i + 1 < stop → g ⟨i, by omega⟩ < g ⟨i + 1, by omega⟩)

theorem adjacentIncreasing_eq_true_iff (n start stop : Nat) (g : Fin n → Nat) :
    adjacentIncreasing n start stop g = true ↔
      ∀ i j : Fin n, start ≤ i.1 → i < j → j.1 < stop → g i < g j := by
  let g' : Nat → Nat := fun k => if h : k < n then g ⟨k, h⟩ else 0
  have hg : ∀ i : Fin n, g' i = g i := fun i => by simp [g', i.2]
  have e := Nat.all_eq_true_iff_forall_fin (n := n - 1)
    (fun i : Fin (n - 1) => start ≤ i.1 → i.1 + 1 < stop → g ⟨i.1, by omega⟩ < g ⟨i.1 + 1, by omega⟩)
  unfold adjacentIncreasing
  rw [e]
  constructor
  · intro h i j hi hij hj
    have := Nat.rel_of_forall_rel_succ_of_Ico (· < ·) (f := g') (a := i.1) (b := j.1)
      (fun k hk hkj => by
        have := h ⟨k, by have := j.2; omega⟩ (show start ≤ k by omega) (show k + 1 < stop by omega)
        simpa [g', show k + 1 < n by have := j.2; omega, show k < n by have := j.2; omega] using this)
      hij
    rwa [hg, hg] at this
  · intro h k hk hk2
    exact h ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ hk (by simp [Fin.lt_def]) hk2

/-- The pointer conditions on `g` over `k` positions, as `Nat.all` loops: not empty, the first entry
`0`, every entry at most the next one, every entry at most `nValues`. -/
def offsetsValidCheck (k nValues : Nat) (g : Fin k → Nat) : Bool :=
  if h : 0 < k then
    decide (g ⟨0, h⟩ = 0) &&
      Nat.all (k - 1) (fun i hi => decide (g ⟨i, by omega⟩ ≤ g ⟨i + 1, by omega⟩)) &&
      Nat.all k (fun i hi => decide (g ⟨i, hi⟩ ≤ nValues))
  else false

theorem offsetsValidCheck_eq_true_iff (k nValues : Nat) (g : Fin k → Nat) :
    offsetsValidCheck k nValues g = true ↔
      ∃ h : 0 < k, g ⟨0, h⟩ = 0 ∧ (∀ (i : Nat) (hi : i + 1 < k), g ⟨i, by omega⟩ ≤ g ⟨i + 1, hi⟩) ∧
        ∀ i : Fin k, g i ≤ nValues := by
  have e1 := Nat.all_eq_true_iff_forall_fin (n := k - 1)
    (fun i : Fin (k - 1) => g ⟨i.1, by omega⟩ ≤ g ⟨i.1 + 1, by omega⟩)
  have e2 := Nat.all_eq_true_iff_forall_fin (n := k) (fun i : Fin k => g i ≤ nValues)
  unfold offsetsValidCheck
  split
  next h =>
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, e1, e2]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨h, a, fun i hi => b ⟨i, by omega⟩, c⟩,
      fun ⟨_, a, b, c⟩ => ⟨⟨a, fun i => b i (by omega)⟩, c⟩⟩
  next h =>
    simp only [Bool.false_eq_true, false_iff]
    exact fun ⟨h', _⟩ => h h'

/-! ## Binary search on a position range

The lower bound of a value by bisection on `lo ≤ k < hi`, and the entry search on `start ≤ k < min stop n`
built on it (`findSortedFn`, the meaning of `findSorted`). -/

/-- The first position `k` in `lo ≤ k ≤ hi` with `v ≤ g k` by bisection (`hi` if there is none), when
`g` is monotone on `lo ≤ k < hi`. The midpoint is `lo + (hi - lo) / 2`. -/
def lowerBound (g : Nat → Nat) (v lo hi : Nat) : Nat :=
  if lo < hi then
    if g (lo + (hi - lo) / 2) < v then lowerBound g v (lo + (hi - lo) / 2 + 1) hi
    else lowerBound g v lo (lo + (hi - lo) / 2)
  else lo
termination_by hi - lo

theorem lowerBound_bounds (g : Nat → Nat) (v lo hi : Nat) :
    lo ≤ lowerBound g v lo hi ∧ lowerBound g v lo hi ≤ max lo hi := by
  induction lo, hi using lowerBound.induct g v with
  | case1 lo hi h hg ih =>
    rw [lowerBound]; simp only [h, hg, ↓reduceIte]; omega
  | case2 lo hi h hg ih =>
    rw [lowerBound]; simp only [h, hg, ↓reduceIte]; omega
  | case3 lo hi h =>
    rw [lowerBound]; simp only [h, ↓reduceIte]; omega

/-- If every entry of `lo ≤ k < hi` is below `v`, the lower bound is the end `hi`; no hypothesis of
monotonicity. -/
theorem lowerBound_eq_of_forall_lt (g : Nat → Nat) (v lo hi : Nat) (hle : lo ≤ hi)
    (hlt : ∀ k, lo ≤ k → k < hi → g k < v) : lowerBound g v lo hi = hi := by
  induction lo, hi using lowerBound.induct g v with
  | case1 lo hi h hg ih =>
    rw [lowerBound]; simp only [h, hg, ↓reduceIte]
    exact ih (by omega) fun k hk1 hk2 => hlt k (by omega) hk2
  | case2 lo hi h hg ih =>
    exact absurd (hlt _ (by omega) (by omega)) hg
  | case3 lo hi h =>
    rw [lowerBound]; simp only [h, ↓reduceIte]; omega

/-- With an empty range `hi ≤ lo` the lower bound is `lo`. -/
theorem lowerBound_of_le (g : Nat → Nat) (v lo hi : Nat) (h : hi ≤ lo) : lowerBound g v lo hi = lo := by
  rw [lowerBound]; simp only [show ¬ lo < hi by omega, ↓reduceIte]

/-- The result of `lowerBound` on a range where `g` is monotone: the entries before it are below `v`,
the entries from it on are at least `v`. -/
theorem lowerBound_spec (g : Nat → Nat) (v lo hi : Nat)
    (hm : ∀ i j, lo ≤ i → i ≤ j → j < hi → g i ≤ g j) :
    lo ≤ lowerBound g v lo hi ∧ lowerBound g v lo hi ≤ max lo hi ∧
      (∀ k, lo ≤ k → k < lowerBound g v lo hi → g k < v) ∧
      (∀ k, lowerBound g v lo hi ≤ k → k < hi → v ≤ g k) := by
  induction lo, hi using lowerBound.induct g v with
  | case1 lo hi h hg ih =>
    have ⟨a, b, c, d⟩ := ih (fun i j hi hij hj => hm i j (by omega) hij hj)
    rw [lowerBound]; simp only [h, hg, ↓reduceIte]
    refine ⟨by omega, by omega, fun k hk1 hk2 => ?_, d⟩
    by_cases hk : k < lo + (hi - lo) / 2 + 1
    · exact Nat.lt_of_le_of_lt (hm k _ hk1 (by omega) (by omega)) hg
    · exact c k (by omega) hk2
  | case2 lo hi h hg ih =>
    have ⟨a, b, c, d⟩ := ih (fun i j hi hij hj => hm i j hi hij (by omega))
    rw [lowerBound]; simp only [h, hg, ↓reduceIte]
    refine ⟨a, by omega, c, fun k hk1 hk2 => ?_⟩
    by_cases hk : k < lo + (hi - lo) / 2
    · exact d k hk1 hk
    · exact Nat.le_trans (Nat.not_lt.1 hg) (hm _ k (by omega) (by omega) hk2)
  | case3 lo hi h =>
    rw [lowerBound]; simp only [h, ↓reduceIte]
    exact ⟨Nat.le_refl _, by omega, fun k hk1 hk2 => by omega, fun k hk1 hk2 => by omega⟩

/-- The position `r` as an answer: `some r` if it is in `min stop n` and its entry is `v`. -/
def pickAt (n stop : Nat) (f : Fin n → Nat) (v r : Nat) : Option (Fin n) :=
  if h : r < min stop n then
    if f ⟨r, by omega⟩ = v then some ⟨r, by omega⟩ else none
  else none

/-- The position `k` with `start ≤ k < min stop n` whose entry `f k` is `v`, found by bisection on the
lower bound of `v`; correct when `f` is strictly increasing on the range. -/
def findSortedFn (n start stop : Nat) (f : Fin n → Nat) (v : Nat) : Option (Fin n) :=
  pickAt n stop f v
    (lowerBound (fun k => if h : k < n then f ⟨k, h⟩ else 0) v start (min stop n))

/-- A position that is found is in the range and has the entry `v`; no hypothesis on `f`. -/
theorem findSortedFn_spec {n start stop : Nat} {f : Fin n → Nat} {v : Nat} {k : Fin n}
    (h : findSortedFn n start stop f v = some k) : start ≤ k.1 ∧ k.1 < stop ∧ f k = v := by
  unfold findSortedFn at h
  have hb := (lowerBound_bounds (fun k => if h : k < n then f ⟨k, h⟩ else 0) v start (min stop n)).1
  generalize lowerBound (fun k => if h : k < n then f ⟨k, h⟩ else 0) v start (min stop n) = r at h hb
  unfold pickAt at h
  split at h
  next hr =>
    split at h
    next hf =>
      cases h
      exact ⟨hb, show r < stop by omega, hf⟩
    next => simp at h
  next => simp at h

/-- Strictly increasing on `start ≤ k < stop`. -/
abbrev StrictOn (n start stop : Nat) (f : Fin n → Nat) : Prop :=
  ∀ i j : Fin n, start ≤ i.1 → i < j → j.1 < stop → f i < f j

/-- On a strictly increasing range the search finds exactly the positions with the entry `v`. -/
theorem findSortedFn_eq_some_iff {n start stop : Nat} {f : Fin n → Nat}
    (hf : StrictOn n start stop f) (v : Nat) (k : Fin n) :
    findSortedFn n start stop f v = some k ↔ start ≤ k.1 ∧ k.1 < stop ∧ f k = v := by
  refine ⟨findSortedFn_spec, fun ⟨h1, h2, h3⟩ => ?_⟩
  let g : Nat → Nat := fun k => if h : k < n then f ⟨k, h⟩ else 0
  have hg : ∀ i (hi : i < n), g i = f ⟨i, hi⟩ := fun i hi => by simp [g, hi]
  have hm : ∀ i j, start ≤ i → i ≤ j → j < min stop n → g i ≤ g j := by
    intro i j hi hij hj
    rw [hg i (by omega), hg j (by omega)]
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (hf ⟨i, by omega⟩ ⟨j, by omega⟩ hi hlt (show j < stop by omega))
  have ⟨_, _, hlt, hge⟩ := lowerBound_spec g v start (min stop n) hm
  have hkv : g k.1 = v := by rw [hg k.1 k.2]; exact h3
  have hr : lowerBound g v start (min stop n) = k.1 := by
    generalize hR : lowerBound g v start (min stop n) = r at hlt hge
    have h4 : ¬ k.1 < r := fun h => by have := hlt k.1 h1 h; omega
    have h5 : ¬ r < k.1 := fun h => by
      have := hge r (Nat.le_refl _) (by omega)
      have h6 := hf ⟨r, by omega⟩ k (show start ≤ r by omega) h h2
      rw [hg r (by omega)] at this
      rw [h3] at h6
      omega
    omega
  unfold findSortedFn
  rw [hr]
  unfold pickAt
  simp only [show k.1 < min stop n by omega, h3, ↓reduceDIte, ↓reduceIte]

theorem findSortedFn_eq_none_iff {n start stop : Nat} {f : Fin n → Nat}
    (hf : StrictOn n start stop f) (v : Nat) :
    findSortedFn n start stop f v = none ↔ ∀ k : Fin n, start ≤ k.1 → k.1 < stop → f k ≠ v := by
  constructor
  · intro h k h1 h2 h3
    have := (findSortedFn_eq_some_iff hf v k).2 ⟨h1, h2, h3⟩
    rw [h] at this
    cases this
  · intro h
    cases e : findSortedFn n start stop f v with
    | none => rfl
    | some k =>
      have := findSortedFn_spec e
      exact absurd this.2.2 (h k this.1 this.2.1)

/-! ## The formulas of the operations -/

/-- The meaning of `foldl`: the left fold of `f` over the entries `entry x i`. The cold formula of the size
rule; it runs only for an array of `USize.size` entries or more. -/
@[noinline] def foldlFormula {β : Type} (x : Quot (Storage.Equiv (n := n))) (f : β → Nat → β)
    (init : β) : β :=
  Fin.foldl n (fun acc i => f acc (entry x i)) init

/-- The meaning of `map`: the array of the entries `f (entry x i)`, in the storage that `bound` chooses.
The cold formula of the size rule. -/
@[noinline] def mapFormula (bound : Nat) (f : Nat → Nat) (x : Quot (Storage.Equiv (n := n)))
    (h : ∀ i : Fin n, f (entry x i) < bound) : Quot (Storage.Equiv (n := n)) :=
  Quot.mk _ (Storage.ofFn n bound (fun i => f (entry x i)) h)

/-- The meaning of `isBounded`: every entry is below `m`, as a loop. The cold formula of the size rule. -/
@[noinline] def boundedFormula (x : Quot (Storage.Equiv (n := n))) (m : Nat) : Bool :=
  Nat.all n fun i hi => decide (entry x ⟨i, hi⟩ < m)

/-- The meaning of `isSorted`: the neighbours of the positions `start ≤ k < stop` are strictly increasing
(`adjacentIncreasing`). The cold formula of the size rule. -/
@[noinline] def sortedFormula (x : Quot (Storage.Equiv (n := n))) (start stop : Nat) : Bool :=
  adjacentIncreasing n start stop (entry x)

/-- The meaning of `isOffsetsValid`: the pointer conditions on the entries (`offsetsValidCheck`). The cold
formula of the size rule. -/
@[noinline] def offsetsFormula (x : Quot (Storage.Equiv (n := n))) (nValues : Nat) : Bool :=
  offsetsValidCheck n nValues (entry x)

/-- The meaning of `findSorted`: the bisection on the `Nat` entries (`findSortedFn`). The cold formula of
the size rule. -/
@[noinline] def findSortedFormula (x : Quot (Storage.Equiv (n := n))) (start stop v : Nat) :
    Option (Fin n) :=
  findSortedFn n start stop (entry x) v

end IndexArray.Internal

end NumLean
