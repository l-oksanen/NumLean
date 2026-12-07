/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Range.RcoLoops
public import NumLean.Loop.Internal.ForAllSimpAttr

/-!
# Lemmas of `for_all_fast` over `ℕ` ranges

The public statements for reasoning about a `for_all_fast` loop over `lo...hi : Std.Rco ℕ`, so that
proofs need no name from `NumLean/Loop/Internal/`:

* `LawfulForAllIn'.entries_rco_nat`: the entries of `lo...hi` are `List.range' lo (hi - lo)`;
* `ForAllIn'.forAllIn'_rco_eq_foldl_range'`: a loop whose pass does not read the membership proof
  is the fold over `List.range' lo (hi - lo)`;
* `ForAllIn'.forAllIn'_mprod₂_eq` … `forAllIn'_mprod₆_eq`: a loop with `n` mutable variables
  (`for_all_fast` runs it with the arity instance, the components unboxed) is the base loop on the
  `MProd` state, so the lemmas about the base loop apply to it.

The simp set `for_all_simp` removes the `do` sugar of a `for_all_fast` block (the `Id` wrappers), so
that `simp only [foo, for_all_simp]` leaves the loop `ForAllIn'.forAllIn' xs init f` for the lemmas
above.

The loops and their instances are in `NumLean/Loop/Internal/ForAllRcoNative.lean`.
-/

@[expose] public section

namespace NumLean

attribute [for_all_simp] Id.run_bind Id.run_pure ForAllIn'.run_forAllIn'

/-- The entries of a `ℕ` range `xs` are `List.range' xs.lower (xs.upper - xs.lower)`, in order. -/
theorem LawfulForAllIn'.entries_rco_nat {β : Type v} (xs : Std.Rco ℕ) :
    (LawfulForAllIn'.entries β xs).map Subtype.val = List.range' xs.lower (xs.upper - xs.lower) :=
  rcoNativeEntries_nat_map_val xs

/-- A `for_all_fast` loop over a `ℕ` range whose pass at `a` is `F a` is the left fold of `F` over
`List.range' xs.lower (xs.upper - xs.lower)`. -/
theorem ForAllIn'.forAllIn'_rco_eq_foldl_range' {β : Type v} (xs : Std.Rco ℕ) (init : β)
    (F : ℕ → β → β) (f : (a : ℕ) → a ∈ xs → β → β) (hf : ∀ a ha s, f a ha s = F a s) :
    ForAllIn'.forAllIn' xs init f =
      (List.range' xs.lower (xs.upper - xs.lower)).foldl (fun s a => F a s) init := by
  rw [LawfulForAllIn'.forAllIn'_eq_foldl, ← LawfulForAllIn'.entries_rco_nat (β := β), List.foldl_map]
  simp only [hf]

section MProd

variable {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] (xs : Std.Rco α)

/-- The loop of `for_all_fast` with two mutable variables is the base loop on the `MProd` state. -/
theorem ForAllIn'.forAllIn'_mprod₂_eq {β γ : Type v} (init : MProd β γ)
    (f : (a : α) → a ∈ xs → MProd β γ → MProd β γ) :
    @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNativeMProd2 xs init f =
      @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNative xs init f :=
  forAllInRcoNativeMProd2Loop_eq_foldRcoNativeLoop xs xs.upper rfl xs.lower
    (RcoNativeStep.le_refl xs.lower) init.1 init.2 f

/-- The loop of `for_all_fast` with three mutable variables is the base loop on the `MProd`
state. -/
theorem ForAllIn'.forAllIn'_mprod₃_eq {β γ δ : Type v} (init : MProd β (MProd γ δ))
    (f : (a : α) → a ∈ xs → MProd β (MProd γ δ) → MProd β (MProd γ δ)) :
    @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNativeMProd3 xs init f =
      @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNative xs init f :=
  forAllInRcoNativeMProd3Loop_eq_foldRcoNativeLoop xs xs.upper rfl xs.lower
    (RcoNativeStep.le_refl xs.lower) init.1 init.2.1 init.2.2 f

/-- The loop of `for_all_fast` with four mutable variables is the base loop on the `MProd`
state. -/
theorem ForAllIn'.forAllIn'_mprod₄_eq {β γ δ ε : Type v} (init : MProd β (MProd γ (MProd δ ε)))
    (f : (a : α) → a ∈ xs → MProd β (MProd γ (MProd δ ε)) → MProd β (MProd γ (MProd δ ε))) :
    @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNativeMProd4 xs init f =
      @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNative xs init f :=
  forAllInRcoNativeMProd4Loop_eq_foldRcoNativeLoop xs xs.upper rfl xs.lower
    (RcoNativeStep.le_refl xs.lower) init.1 init.2.1 init.2.2.1 init.2.2.2 f

/-- The loop of `for_all_fast` with five mutable variables is the base loop on the `MProd`
state. -/
theorem ForAllIn'.forAllIn'_mprod₅_eq {β γ δ ε ζ : Type v}
    (init : MProd β (MProd γ (MProd δ (MProd ε ζ))))
    (f : (a : α) → a ∈ xs → MProd β (MProd γ (MProd δ (MProd ε ζ))) →
      MProd β (MProd γ (MProd δ (MProd ε ζ)))) :
    @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNativeMProd5 xs init f =
      @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNative xs init f :=
  forAllInRcoNativeMProd5Loop_eq_foldRcoNativeLoop xs xs.upper rfl xs.lower
    (RcoNativeStep.le_refl xs.lower) init.1 init.2.1 init.2.2.1 init.2.2.2.1 init.2.2.2.2 f

/-- The loop of `for_all_fast` with six mutable variables is the base loop on the `MProd`
state. -/
theorem ForAllIn'.forAllIn'_mprod₆_eq {β γ δ ε ζ η : Type v}
    (init : MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η)))))
    (f : (a : α) → a ∈ xs → MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η)))) →
      MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η))))) :
    @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNativeMProd6 xs init f =
      @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNative xs init f :=
  forAllInRcoNativeMProd6Loop_eq_foldRcoNativeLoop xs xs.upper rfl xs.lower
    (RcoNativeStep.le_refl xs.lower) init.1 init.2.1 init.2.2.1 init.2.2.2.1 init.2.2.2.2.1
    init.2.2.2.2.2 f

end MProd

end NumLean
