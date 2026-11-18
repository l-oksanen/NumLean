module

public import NumLean.Mathlib.Data.Nat.All
public import NumLean.Mathlib.Data.Nat.Chain

/-!
# `Sorted` and `OffsetsValid` on positions: the formulas of the checks

The facts behind `IndexArray.Sorted` and `IndexArray.OffsetsValid` (`NumLean/Storage/IndexArray.lean`),
stated for a function `g` of the positions so that they do not mention `IndexArray`. Strictly increasing on
the positions `start ≤ k < stop` is the same as `g k < g (k + 1)` for the neighbouring positions in the
range, and the `Nat.all` loop `adjacentIncreasing` over the neighbours decides it.
`offsetsValidCheck` decides the pointer conditions. They are the meaning (the cold formula) of `isSorted`
and `isOffsetsValid`, which the kernels in `Storage/Internal/IndexArray/Kernels.lean` are proved equal to.
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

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

end IndexArray.Internal

end NumLean
