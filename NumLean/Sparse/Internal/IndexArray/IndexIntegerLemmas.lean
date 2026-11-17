module

public import NumLean.Sparse.Internal.IndexArray.IndexInteger

/-!
# The loops of `IndexInteger`, in `Nat` positions

What `foldRange`, `allRange`, `allAdjacent` and `map` of `IndexInteger.lean` compute, from the laws of
the class (`toNat_toUSize`, `uget_ofUFn`): the position of an entry is the `Nat` `k`, its reading is
`uget s k.toUSize`, and a loop over `start...stop` visits `start.toNat, …, stop.toNat - 1` in order.
The kernel proofs of `Internal/IndexArray/` use only these statements.

* `rcoNativeEntriesFrom_usize_map_toNat`: the enumeration of a `USize` range, as that of `Nat`;
* `foldRange_eq_foldl`, `foldRange_full_eq_foldl`: the fold, over a range and over a whole store;
* `allRange_eq_true_iff`, `allAdjacent_eq_true_iff`: the early-exit tests, as the `∀` they decide;
* `uget_map`: reading the mapped store;
* `toNat_usize`: the size of a store as a `USize`;
* `toNat_toUSize_lt_size`, `toNat_toUSize_lt_size_of_lt`: the position `k.toUSize` of a position below a
  range of the store is a position of the store;
* `toNat_uget_push_lt`, `toNat_uget_push_size`: reading a pushed store, in values.
-/

@[expose] public section

namespace NumLean

/-- The enumeration of a `USize` range from `i` has the positions `i.toNat, …, xs.upper.toNat - 1`.
The analogue of `rcoNativeEntriesFrom_nat_map_val`. -/
theorem rcoNativeEntriesFrom_usize_map_toNat (xs : Std.Rco USize) (i : USize)
    (hlo : xs.lower ≤ i) :
    (rcoNativeEntriesFrom xs i hlo).map (fun a => a.1.toNat) =
      List.range' i.toNat (xs.upper.toNat - i.toNat) := by
  unfold rcoNativeEntriesFrom
  split
  · rename_i hhi
    have h1 := USize.toNat_add_one_of_lt hhi
    have h2 := USize.lt_iff_toNat_lt.mp hhi
    change i.toNat ::
        (rcoNativeEntriesFrom xs (i + 1) (RcoNativeStep.lower_le_next hlo hhi)).map
          (fun a => a.1.toNat) = _
    rw [rcoNativeEntriesFrom_usize_map_toNat xs (i + 1) (RcoNativeStep.lower_le_next hlo hhi), h1]
    have hsub : xs.upper.toNat - i.toNat = (xs.upper.toNat - (i.toNat + 1)) + 1 := by omega
    rw [hsub]
    simp [List.range'_succ]
  · rename_i hhi
    have hsub : xs.upper.toNat - i.toNat = 0 := by
      have : ¬ i.toNat < xs.upper.toNat := fun hh => hhi (USize.lt_iff_toNat_lt.mpr hh)
      omega
    simp [hsub]
termination_by xs.upper.toNat - i.toNat
decreasing_by
  have h1 := USize.toNat_add_one_of_lt (by assumption : i < xs.upper)
  have := USize.lt_iff_toNat_lt.mp (by assumption : i < xs.upper)
  rw [h1]
  omega

namespace IndexInteger

variable {ι : Type} [IndexInteger ι]

/-- A fold over two lists whose elements have the same positions is the same fold. -/
private theorem foldl_eq_of_map_eq {α β γ : Type _} (φ : α → Nat) (ψ : β → Nat) (xs : List α)
    (ys : List β) (h : xs.map φ = ys.map ψ) (F : γ → α → γ) (G : γ → β → γ)
    (hFG : ∀ c a b, φ a = ψ b → F c a = G c b) (init : γ) :
    xs.foldl F init = ys.foldl G init := by
  induction xs generalizing ys init with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.foldl_cons]
      rw [hFG init x y h.1]
      exact ih ys h.2 _

theorem toNat_usize (s : Store ι) (h : size s < USize.size) : (usize s).toNat = size s :=
  IndexArray.Internal.toNat_toUSize_of_lt _ h

/-- The `USize` of a position below `stop` is a position of `s`. -/
theorem toNat_toUSize_lt_size (s : Store ι) (stop k : Nat) (hstop : stop ≤ size s)
    (hsize : stop < USize.size) (hk : k < stop) : k.toUSize.toNat < size s := by
  rw [IndexArray.Internal.toNat_toUSize_of_lt _ (Nat.lt_trans hk hsize)]
  omega

/-- The position `j.toUSize` of a position `j < n` of a range `n ≤ size s` is a position of the store. -/
theorem toNat_toUSize_lt_size_of_lt {s : Store ι} {n : USize} (hn : n.toNat ≤ size s) {j : Nat}
    (hj : j < n.toNat) : j.toUSize.toNat < size s :=
  toNat_toUSize_lt_size s n.toNat j hn n.toNat_lt_size hj

/-- Reading two equal positions gives the same entry. -/
theorem uget_congr (s : Store ι) {a b : USize} (h : a = b) (ha : a.toNat < size s)
    (hb : b.toNat < size s) : uget s a ha = uget s b hb := by
  subst h; rfl

/-- The position of `k ∈ List.range' start (stop - start)` is below `stop`. -/
theorem lt_of_mem_range' {start stop k : Nat}
    (hk : k ∈ List.range' start (stop - start)) : k < stop := by
  rw [List.mem_range'_1] at hk
  omega

/-- The fold `foldRange s start stop h init f` visits the positions `start.toNat, …, stop.toNat - 1`
in order, reading each entry once: entry `k` is `uget s k.toUSize`. -/
theorem foldRange_eq_foldl {β : Type _} (s : Store ι) (start stop : USize)
    (h : stop.toNat ≤ size s) (init : β) (f : β → ι → β) :
    foldRange s start stop h init f =
      (List.range' start.toNat (stop.toNat - start.toNat)).attach.foldl
        (fun acc k => f acc (uget s k.1.toUSize
          (toNat_toUSize_lt_size s stop.toNat k.1 h stop.toNat_lt_size
            (lt_of_mem_range' k.2)))) init := by
  unfold foldRange
  change foldRcoNativeLoop (start...stop) stop rfl start (RcoNativeStep.le_refl start) init _ = _
  rw [foldRcoNativeLoop_eq_foldl]
  refine foldl_eq_of_map_eq (fun a => a.1.toNat) (fun k => k.1) _ _ ?_ _ _ ?_ init
  · rw [rcoNativeEntriesFrom_usize_map_toNat]
    exact (List.attach_map_subtype_val _).symm
  · rintro c ⟨a, ha⟩ ⟨k, hk⟩ hak
    simp only at hak
    have : k.toUSize = a := by
      apply USize.toNat_inj.mp
      rw [IndexArray.Internal.toNat_toUSize_of_lt _ (Nat.lt_trans (lt_of_mem_range' hk)
        stop.toNat_lt_size), hak]
    subst this
    rfl

/-- On a whole store (`size s < USize.size`), `foldRange s 0 (usize s) _ init f` is the left fold of `f`
over the entries `uget s k.toUSize`, `k < size s`, in order. -/
theorem foldRange_full_eq_foldl {β : Type _} (s : Store ι) (hs : size s < USize.size)
    (h : (usize s).toNat ≤ size s) (init : β) (f : β → ι → β) :
    foldRange s 0 (usize s) h init f =
      (List.finRange (size s)).foldl
        (fun acc k => f acc (uget s k.1.toUSize
          (toNat_toUSize_lt_size s (size s) k.1 (Nat.le_refl _) hs k.2))) init := by
  unfold foldRange
  change foldRcoNativeLoop (0...usize s) (usize s) rfl 0 (RcoNativeStep.le_refl 0) init _ = _
  rw [foldRcoNativeLoop_eq_foldl]
  refine foldl_eq_of_map_eq (fun a => a.1.toNat) (fun k => k.1) _ _ ?_ _ _ ?_ init
  · rw [rcoNativeEntriesFrom_usize_map_toNat, List.map_coe_finRange_eq_range, toNat_usize s hs]
    simp [List.range_eq_range']
  · rintro c ⟨a, ha⟩ k hak
    simp only at hak
    have : k.1.toUSize = a := by
      apply USize.toNat_inj.mp
      rw [IndexArray.Internal.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hs), hak]
    subst this
    rfl

/-- `allRange.loop` from the position `k` on: `p` holds at every position `j` with `k ≤ j < stop`. -/
theorem allRange.loop_eq_true_iff (s : Store ι) (stop : USize) (h : stop.toNat ≤ size s)
    (p : ι → Bool) (k : USize) :
    allRange.loop s stop h p k = true ↔
      ∀ (j : USize) (hj : j.toNat < size s), k.toNat ≤ j.toNat → j.toNat < stop.toNat →
        p (uget s j hj) = true := by
  rw [allRange.loop]
  by_cases hk : k < stop
  · have hk' := USize.lt_iff_toNat_lt.mp hk
    have hadd := USize.toNat_add_one_of_lt hk
    simp only [hk, ↓reduceDIte]
    by_cases hp : p (uget s k (Nat.lt_of_lt_of_le hk' h)) = true
    · simp only [hp, ↓reduceIte]
      rw [allRange.loop_eq_true_iff]
      constructor
      · intro hall j hj hkj hjs
        by_cases hjk : j.toNat = k.toNat
        · have : j = k := USize.toNat_inj.mp hjk
          subst this
          exact hp
        · exact hall j hj (by rw [hadd]; omega) hjs
      · intro hall j hj hkj hjs
        exact hall j hj (by rw [hadd] at hkj; omega) hjs
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      exact hp (hall k (Nat.lt_of_lt_of_le hk' h) (Nat.le_refl _) hk')
  · have hk' : ¬ k.toNat < stop.toNat := fun hh => hk (USize.lt_iff_toNat_lt.mpr hh)
    simp only [hk, ↓reduceDIte, true_iff]
    intro j hj hkj hjs
    omega
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- `p` holds at every position `start.toNat ≤ j < stop.toNat` of `s`: what `allRange` decides. -/
theorem allRange_eq_true_iff (s : Store ι) (start stop : USize) (h : stop.toNat ≤ size s)
    (p : ι → Bool) :
    allRange s start stop h p = true ↔
      ∀ (k : Nat) (hk : k < stop.toNat), start.toNat ≤ k →
        p (uget s k.toUSize (toNat_toUSize_lt_size s stop.toNat k h stop.toNat_lt_size hk)) =
          true := by
  unfold allRange
  rw [allRange.loop_eq_true_iff]
  constructor
  · intro hall k hk hsk
    refine hall _ _ ?_ ?_
    · rw [IndexArray.Internal.toNat_toUSize_of_lt _ (Nat.lt_trans hk stop.toNat_lt_size)]
      exact hsk
    · rw [IndexArray.Internal.toNat_toUSize_of_lt _ (Nat.lt_trans hk stop.toNat_lt_size)]
      exact hk
  · intro hall j hj hsj hjs
    have hjj : j.toNat.toUSize = j :=
      USize.toNat_inj.mp (IndexArray.Internal.toNat_toUSize_of_lt _ j.toNat_lt_size)
    have := hall j.toNat hjs hsj
    rwa [uget_congr s hjj _ hj] at this

/-- `allAdjacent.loop` from the position `k` on, `prev` being the entry before `k`: `p prev s[k]` holds
if `k < stop`, and `p` holds for every pair of positions `j`, `j'` with `j' = j + 1`, `k ≤ j` and
`j' < stop`. -/
theorem allAdjacent.loop_eq_true_iff (s : Store ι) (stop : USize) (h : stop.toNat ≤ size s)
    (p : ι → ι → Bool) (prev : ι) (k : USize) :
    allAdjacent.loop s stop h p prev k = true ↔
      (∀ hk : k.toNat < stop.toNat, p prev (uget s k (Nat.lt_of_lt_of_le hk h)) = true) ∧
      ∀ (j j' : USize) (hj : j.toNat < size s) (hj' : j'.toNat < size s), k.toNat ≤ j.toNat →
        j'.toNat = j.toNat + 1 → j'.toNat < stop.toNat → p (uget s j hj) (uget s j' hj') = true := by
  rw [allAdjacent.loop]
  by_cases hk : k < stop
  · have hk' := USize.lt_iff_toNat_lt.mp hk
    have hadd := USize.toNat_add_one_of_lt hk
    simp only [hk, ↓reduceDIte]
    by_cases hp : p prev (uget s k (Nat.lt_of_lt_of_le hk' h)) = true
    · rw [show ∀ A : Bool, (if p prev (uget s k (Nat.lt_of_lt_of_le hk' h)) = true then A else false) = A
          from fun A => by simp [hp], allAdjacent.loop_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun _ => hp, ?_⟩
        intro j j' hj hj' hkj hj'j hj's
        by_cases hjk : j.toNat = k.toNat
        · have e1 : j = k := USize.toNat_inj.mp hjk
          subst e1
          have e2 : j' = j + 1 := USize.toNat_inj.mp (by rw [hadd, hj'j])
          subst e2
          exact h1 hj's
        · exact h2 j j' hj hj' (by rw [hadd]; omega) hj'j hj's
      · rintro ⟨_, h2⟩
        refine ⟨fun hk1 => ?_, fun j j' hj hj' hkj hj'j hj's => ?_⟩
        · exact h2 k (k + 1) (Nat.lt_of_lt_of_le hk' h) (Nat.lt_of_lt_of_le hk1 h) (Nat.le_refl _)
            hadd hk1
        · exact h2 j j' hj hj' (by rw [hadd] at hkj; omega) hj'j hj's
    · rw [show ∀ A : Bool, (if p prev (uget s k (Nat.lt_of_lt_of_le hk' h)) = true then A else false) =
          false from fun A => by simp [hp]]
      exact ⟨fun hf => absurd hf (by decide), fun ⟨h1, _⟩ => absurd (h1 hk') hp⟩
  · have hk' : ¬ k.toNat < stop.toNat := fun hh => hk (USize.lt_iff_toNat_lt.mpr hh)
    simp only [hk, ↓reduceDIte, true_iff]
    refine ⟨fun hh => absurd hh hk', ?_⟩
    intro j j' hj hj' hkj hj'j hj's
    omega
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- `p s[j] s[j + 1]` holds for every pair of positions `start.toNat ≤ j`, `j + 1 < stop.toNat`:
what `allAdjacent` decides. -/
theorem allAdjacent_eq_true_iff (s : Store ι) (start stop : USize) (h : stop.toNat ≤ size s)
    (p : ι → ι → Bool) :
    allAdjacent s start stop h p = true ↔
      ∀ (j : Nat) (hj : j + 1 < stop.toNat), start.toNat ≤ j →
        p (uget s j.toUSize (toNat_toUSize_lt_size s stop.toNat j h stop.toNat_lt_size
              (Nat.lt_of_succ_lt hj)))
          (uget s (j + 1).toUSize (toNat_toUSize_lt_size s stop.toNat (j + 1) h
              stop.toNat_lt_size hj)) = true := by
  have hto : ∀ k : Nat, k < stop.toNat → k.toUSize.toNat = k := fun k hk =>
    IndexArray.Internal.toNat_toUSize_of_lt _ (Nat.lt_trans hk stop.toNat_lt_size)
  have hlt : ∀ k : Nat, k < stop.toNat → k.toUSize.toNat < size s := fun k hk =>
    toNat_toUSize_lt_size s stop.toNat k h stop.toNat_lt_size hk
  unfold allAdjacent
  by_cases hs : start < stop
  · have hs' := USize.lt_iff_toNat_lt.mp hs
    have hadd := USize.toNat_add_one_of_lt hs
    simp only [hs, ↓reduceDIte]
    rw [allAdjacent.loop_eq_true_iff]
    constructor
    · rintro ⟨h1, h2⟩ j hj hsj
      by_cases hjs : j = start.toNat
      · subst hjs
        have e1 : start.toNat.toUSize = start := USize.toNat_inj.mp (hto _ hs')
        have e2 : (start.toNat + 1).toUSize = start + 1 :=
          USize.toNat_inj.mp (by rw [hto _ hj, hadd])
        rw [uget_congr s e1 _ (Nat.lt_of_lt_of_le hs' h),
          uget_congr s e2 _ (by rw [hadd]; exact Nat.lt_of_lt_of_le hj h)]
        exact h1 (by rw [hadd]; exact hj)
      · exact h2 _ _ (hlt j (Nat.lt_of_succ_lt hj)) (hlt (j + 1) hj)
          (by rw [hadd, hto _ (Nat.lt_of_succ_lt hj)]; omega)
          (by rw [hto _ hj, hto _ (Nat.lt_of_succ_lt hj)]) (by rw [hto _ hj]; exact hj)
    · intro hall
      refine ⟨fun hk => ?_, fun j j' hj hj' hsj hj'j hj's => ?_⟩
      · rw [hadd] at hk
        have := hall start.toNat hk (Nat.le_refl _)
        have e1 : start.toNat.toUSize = start := USize.toNat_inj.mp (hto _ hs')
        have e2 : (start.toNat + 1).toUSize = start + 1 :=
          USize.toNat_inj.mp (by rw [hto _ hk, hadd])
        rwa [uget_congr s e1 _ (Nat.lt_of_lt_of_le hs' h),
          uget_congr s e2 _ (by rw [hadd]; exact Nat.lt_of_lt_of_le hk h)] at this
      · have hjs : j.toNat + 1 < stop.toNat := by omega
        have := hall j.toNat hjs (by rw [hadd] at hsj; omega)
        have e1 : j.toNat.toUSize = j := USize.toNat_inj.mp (hto _ (by omega))
        have e2 : (j.toNat + 1).toUSize = j' := USize.toNat_inj.mp (by rw [hto _ hjs, hj'j])
        rwa [uget_congr s e1 _ hj, uget_congr s e2 _ hj'] at this
  · have hs' : ¬ start.toNat < stop.toNat := fun hh => hs (USize.lt_iff_toNat_lt.mpr hh)
    simp only [hs, ↓reduceDIte, true_iff]
    intro j hj hsj
    omega

/-- On a whole store (`size s < USize.size`), `allAdjacent s 0 (usize s) _ p` decides `p s[j] s[j + 1]` for
every `j + 1 < size s`. -/
theorem allAdjacent_full_eq_true_iff (s : Store ι) (hs : size s < USize.size)
    (h : (usize s).toNat ≤ size s) (p : ι → ι → Bool) :
    allAdjacent s 0 (usize s) h p = true ↔
      ∀ (j : Nat) (hj : j + 1 < size s),
        p (uget s j.toUSize (toNat_toUSize_lt_size s (size s) j (Nat.le_refl _) hs
              (Nat.lt_of_succ_lt hj)))
          (uget s (j + 1).toUSize (toNat_toUSize_lt_size s (size s) (j + 1) (Nat.le_refl _) hs hj))
            = true := by
  rw [allAdjacent_eq_true_iff]
  constructor
  · intro hall j hj
    exact hall j (by rw [toNat_usize s hs]; exact hj) (Nat.zero_le _)
  · intro hall j hj _
    exact hall j (by rwa [toNat_usize s hs] at hj)

/-- Entry `k` of `map s f` is `f` of entry `k` of `s`. -/
theorem uget_map {κ : Type} [IndexInteger κ] (s : Store ι) (f : ι → κ) (k : USize)
    (hk : k.toNat < size s) :
    uget (map s f) k (by rw [size_map]; exact hk) = f (uget s k hk) :=
  uget_ofUFn (size s) (fun k hk => f (uget s k hk)) k hk

/-- An old position of `push s x` reads the old entry. -/
theorem toNat_uget_push_lt (s : Store ι) (x : ι) (k : USize) (hk : k.toNat < size (push s x))
    (h : k.toNat < size s) : toNat (uget (push s x) k hk) = toNat (uget s k h) := by
  simp only [uget_push, h, ↓reduceDIte]

/-- The new last position of `push s x` reads `x`. -/
theorem toNat_uget_push_size (s : Store ι) (x : ι) (k : USize) (hk : k.toNat < size (push s x))
    (h : k.toNat = size s) : toNat (uget (push s x) k hk) = toNat x := by
  simp only [uget_push, show ¬ k.toNat < size s by omega, ↓reduceDIte]

end IndexInteger

end NumLean
