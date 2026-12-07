/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexInteger

/-!
# The proofs of the `allAdjacent` laws of `IndexInteger`

The early-exit test `allAdjacent` of `Storage/IndexInteger.lean` decides a `∀` over the pairs of neighbouring
positions of a range: `allAdjacent_loop_eq_true_iff` for the loop and `allAdjacent_eq_true_iff` for the test.
`Storage/IndexIntegerLemmas.lean` states them (`IndexInteger.allAdjacent.loop_eq_true_iff`,
`IndexInteger.allAdjacent_eq_true_iff`) with these as proofs; the two helpers `toNat_toUSize_lt_size` and
`uget_congr` are stated there in the same way.
-/

@[expose] public section

namespace NumLean

namespace IndexInteger

namespace Internal

variable {ι : Type} [IndexInteger ι]

/-- The `USize` of a position below `stop` is a position of `s`. -/
theorem toNat_toUSize_lt_size (s : Store ι) (stop k : Nat) (hstop : stop ≤ size s)
    (hsize : stop < USize.size) (hk : k < stop) : k.toUSize.toNat < size s := by
  rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans hk hsize)]
  omega

/-- Reading two equal positions gives the same entry. -/
theorem uget_congr (s : Store ι) {a b : USize} (h : a = b) (ha : a.toNat < size s)
    (hb : b.toNat < size s) : uget s a ha = uget s b hb := by
  subst h; rfl

/-- `allAdjacent.loop` from the position `k` on, `prev` being the entry before `k`: `p prev s[k]` holds
if `k < stop`, and `p` holds for every pair of positions `j`, `j'` with `j' = j + 1`, `k ≤ j` and
`j' < stop`. -/
theorem allAdjacent_loop_eq_true_iff (s : Store ι) (stop : USize) (h : stop.toNat ≤ size s)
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
          from fun A => by simp [hp], allAdjacent_loop_eq_true_iff]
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
    USize.toNat_toUSize_of_lt _ (Nat.lt_trans hk stop.toNat_lt_size)
  have hlt : ∀ k : Nat, k < stop.toNat → k.toUSize.toNat < size s := fun k hk =>
    toNat_toUSize_lt_size s stop.toNat k h stop.toNat_lt_size hk
  unfold allAdjacent
  by_cases hs : start < stop
  · have hs' := USize.lt_iff_toNat_lt.mp hs
    have hadd := USize.toNat_add_one_of_lt hs
    simp only [hs, ↓reduceDIte]
    rw [allAdjacent_loop_eq_true_iff]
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

end Internal

end IndexInteger

end NumLean
