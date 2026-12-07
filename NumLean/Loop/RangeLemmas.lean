/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Range
public import NumLean.Loop.Range.Rco
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lemmas on finite views of ranges

The laws of `Fold.FinRangeView` (`toFin_fromFin`, `fromFin_toFin`, `prod_entries_eq_fin_prod`,
`fold_eq_fin_prod`), the view `finViewNat` of the Nat range `lo...hi` with `fold_nat_eq_fin_foldl`,
the fallback `fold_eq_fin_foldl_of_entries`, `Fin.equivZeroRange` and `Fin.val_ofMem`. It serves `FinRangeView` in
`NumLean/Loop/Range.lean`; it imports `Loop/Internal/RcoNative` because the Nat-range view needs the
instances of `Std.Rco Nat`.
-/

@[expose] public section

namespace NumLean

namespace Fold

namespace FinRangeView

variable {ρ : Type u} {α : Type v} {d : Membership α ρ}
    [FoldEntries ρ α d] [Fold ρ] [LawfulFold ρ α d] {xs : ρ}

@[simp]
theorem Lemmas.toFin_fromFin (view : FinRangeView xs) (i : Fin view.size) :
    view.toFin (view.fromFin i) ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin view) i) = i :=
  view.equiv.apply_symm_apply i

open NumLean.Fold.FinRangeView.Lemmas

@[simp]
theorem Lemmas.fromFin_toFin (view : FinRangeView xs) (a : α) (h : a ∈ xs) :
    view.fromFin (view.toFin a h) = a :=
  congrArg Subtype.val (view.equiv.symm_apply_apply ⟨a, h⟩)

@[to_additive]
theorem Lemmas.prod_entries_eq_fin_prod [DecidableEq {a : α // a ∈ xs}] [CommMonoid A]
    (view : FinRangeView xs)
    (f : {a : α // a ∈ xs} → A) :
    ∏ a ∈ (NumLean.entries xs).toFinset, f a =
      ∏ i : Fin view.size, f ⟨view.fromFin i, (NumLean.Fold.FinRangeView.Lemmas.mem_fromFin view) i⟩ := by
  rw [view.entries_eq]
  have hnodup : ((List.finRange view.size).map view.equiv.symm).Nodup := by
    rw [← view.entries_eq]
    exact LawfulFold.entries_nodup (xs := xs)
  rw [List.prod_toFinset _ hnodup]
  rw [Fin.prod_univ_def]
  rw [List.map_map]
  rfl

@[to_additive]
theorem Lemmas.fold_eq_fin_prod [CommMonoid A] (view : FinRangeView xs) (init : A)
    (f : (a : α) → a ∈ xs → A) :
    Fold.fold xs init (fun a h acc => acc * f a h) =
      init * ∏ i : Fin view.size, f (view.fromFin i) ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin view) i) := by
  rw [(NumLean.Fold.FinRangeView.Lemmas.fold_eq_fin_foldl view)]
  rw [Fin.foldl_eq_foldl_finRange]
  rw [List.foldl_mul_eq_mul_prod]
  rw [Fin.prod_univ_def]
end FinRangeView

/-- Finite view of the Nat range `lo...hi`. -/
def finViewNat (lo hi : Nat) : FinRangeView (lo...hi : Std.Rco Nat) where
  size := hi - lo
  equiv :=
    { toFun := fun a => ⟨a.1 - lo, by
        have h := a.2
        rw [Std.Rco.mem_iff] at h
        change lo ≤ a.1 ∧ a.1 < hi at h
        omega⟩
      invFun := fun i => ⟨lo + i, by
        rw [Std.Rco.mem_iff]
        change lo ≤ lo + i.1 ∧ lo + i.1 < hi
        have hlt : i.1 < hi - lo := i.2
        omega⟩
      left_inv := fun a => by
        have h := a.2
        rw [Std.Rco.mem_iff] at h
        change lo ≤ a.1 ∧ a.1 < hi at h
        apply Subtype.ext
        change lo + (a.1 - lo) = a.1
        omega
      right_inv := fun i => by
        apply Fin.ext
        simp }
  entries_eq := by
    refine List.map_injective_iff.2 Subtype.val_injective ?_
    rw [List.map_map]
    change (rcoNativeEntries (lo...hi : Std.Rco Nat)).map Subtype.val =
      (List.map (fun i : Fin (hi - lo) => lo + i.1) (List.finRange (hi - lo)))
    rw [rcoNativeEntries_nat_map_val]
    rw [List.range'_eq_map_range, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl

theorem fold_nat_eq_fin_foldl {β : Type u} (lo hi : Nat) (init : β)
    (f : (i : Nat) → i ∈ (lo...hi : Std.Rco Nat) → β → β) :
    Fold.fold (lo...hi : Std.Rco Nat) init f =
      Fin.foldl (finViewNat lo hi).size
        (fun acc i => f ((finViewNat lo hi).fromFin i) ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin (finViewNat lo hi)) i) acc)
        init :=
  (NumLean.Fold.FinRangeView.Lemmas.fold_eq_fin_foldl (finViewNat lo hi)) init f

/-- Fallback conversion of any lawful fold to `Fin.foldl` by indexing its concrete `entries` list.

Prefer a range-specific theorem when available, since those usually expose simpler `fromFin` maps. -/
theorem fold_eq_fin_foldl_of_entries {ρ : Type u} {α : Type v}
    {d : Membership α ρ} [FoldEntries ρ α d] [Fold ρ] [LawfulFold ρ α d]
    {xs : ρ} [DecidableEq {a : α // a ∈ xs}] {β : Type w} (init : β)
    (f : (a : α) → a ∈ xs → β → β) :
    Fold.fold xs init f =
      Fin.foldl (FinRangeView.ofEntries (xs := xs)).size
        (fun acc i => f ((FinRangeView.ofEntries (xs := xs)).fromFin i)
          ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin (FinRangeView.ofEntries (xs := xs))) i) acc)
        init :=
  (NumLean.Fold.FinRangeView.Lemmas.fold_eq_fin_foldl (FinRangeView.ofEntries (xs := xs))) init f

end Fold

@[simp] theorem _root_.Fin.val_ofMem {n : Nat} (i : Nat) (h : i ∈ (0...n : Std.Rco Nat)) :
    (Fin.ofMem i h).val = i :=
  rfl

/-- Scalar finite indices are exactly the zero-origin native range `0...n`. -/
def _root_.Fin.equivZeroRange (n : Nat) : Fin n ≃ {i : Nat // i ∈ (0...n : Std.Rco Nat)} where
  toFun i := ⟨i.1, by
    rw [Std.Rco.mem_iff]
    exact ⟨Nat.zero_le i.1, i.2⟩⟩
  invFun i := ⟨i.1, by
    have hmem := i.2
    rw [Std.Rco.mem_iff] at hmem
    exact hmem.2⟩
  left_inv := by
    intro i
    apply Fin.ext
    rfl
  right_inv := by
    intro i
    apply Subtype.ext
    rfl

end NumLean
