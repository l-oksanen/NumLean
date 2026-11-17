module

/-!
# Binary search on a position range

The facts behind `IndexArray.findSorted` (`NumLean/Storage/IndexArray.lean`), stated for a function of the
positions so that they do not mention `IndexArray`: the lower bound of a value by bisection on
`lo ≤ k < hi`, and the entry search on `start ≤ k < min stop n` built on it (`findSortedFn`, the meaning, or
cold formula, of `findSorted`, which its kernel in `Storage/Internal/IndexArray/Kernels.lean` is proved equal to).
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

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

end IndexArray.Internal

end NumLean
