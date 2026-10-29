module

public import NumLean.Data.FinHTuple.Basic
public import NumLean.Data.FinHTuple.FinHTupleMap
public import NumLean.Interfaces.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Intervals

@[expose] public section

namespace NumLean

universe u

namespace FinHTuple

/-- Row-major equivalence between the zero-origin tuple range `0...ns` and the scalar range
`0...ns.numel`. -/
def zeroRangeEquivFin {p : HTuple.Profile} (ns : HTuple Nat p) :
    {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)} ≃
      {i : Nat // i ∈ (0...ns.numel : Std.Rco Nat)} :=
  (zeroRangeEquivFlatFin ns).trans (finEquivZeroRange ns.numel)

/-- Unordered range equivalence between a zero-origin tuple range and its row-major scalar range. -/
def zeroRangeRangeEquivFin {p : HTuple.Profile} (ns : HTuple Nat p) :
    Fold.RangeEquiv
      ((0 : HTuple Nat p)...ns)
      (0...ns.numel : Std.Rco Nat) :=
  Fold.RangeEquiv.ofSubtypeEquivAll.{0, 0, 0, 0, 0, 0} (zeroRangeEquivFin ns)

open Classical in
private theorem sum_zeroRange_eq_fin {p : HTuple.Profile} {M : Type u} [AddCommMonoid M]
    (ns : HTuple Nat p)
    (f : {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)} → M) :
    (∑ idx ∈ (NumLean.entries ((0 : HTuple Nat p)...ns)).toFinset, f idx) =
      ∑ i : Fin ns.numel,
        let idx := (equivFin ns).symm i
        f ⟨idx, val_mem_zero_shape idx⟩ := by
  classical
  let r : Std.Rco (HTuple Nat p) := (0 : HTuple Nat p)...ns
  let e := zeroRangeEquivFlatFin ns
  let s : Finset {idx : HTuple Nat p // idx ∈ r} := (NumLean.entries r).toFinset
  change (∑ idx ∈ s, f idx) =
    ∑ i ∈ (Finset.univ : Finset (Fin ns.numel)),
      let idx := (equivFin ns).symm i
      f ⟨idx, val_mem_zero_shape idx⟩
  refine Finset.sum_bij'
    (fun idx _ => e idx)
    (fun i _ => e.symm i)
    ?_ ?_ ?_ ?_ ?_
  · intro idx hidx
    simp
  · intro i _
    simpa [s] using
      ((inferInstance : LawfulFold.{0, 0, 0} (Std.Rco (HTuple Nat p)) (HTuple Nat p)
        HTuple.Range.instMembershipRcoHTuple).mem_entries (xs := r) (e.symm i).2)
  · intro idx hidx
    simp [e]
  · intro i _
    simp [e]
  · intro idx hidx
    cases idx with
    | mk idx hmem =>
        have hfin : (equivFin ns).symm (e ⟨idx, hmem⟩) = equivZeroRange ns ⟨idx, hmem⟩ := by
          simp [e, zeroRangeEquivFlatFin]
        simp [hfin, equivZeroRange]

section EntriesZeroRange

open Classical

/-- An entry of the enumeration `entries (0...ns)` as a bounded tuple. -/
@[inline]
def ofEntry {p : HTuple.Profile} {ns : HTuple Nat p}
    (j : {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)}) : FinHTuple ns :=
  ⟨j.1, (HTuple.Range.lt_of_mem_zero_range j.2)⟩

private theorem sum_map_entries_zeroRange {p : HTuple.Profile} {M : Type*} [AddCommMonoid M]
    (ns : HTuple Nat p) (g : {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)} → M) :
    ((NumLean.entries ((0 : HTuple Nat p)...ns)).map g).sum =
      ∑ i : Fin ns.numel,
        let idx := (equivFin ns).symm i
        g ⟨idx, val_mem_zero_shape idx⟩ := by
  rw [← sum_zeroRange_eq_fin,
    ← List.sum_toFinset _ (LawfulFold.entries_nodup.{0, 0, 0} ((0 : HTuple Nat p)...ns))]

/-- The sum of `f` over the entries of `0...ns`, read as index tuples, is the sum over the index
type `FinHTuple ns`. -/
theorem sum_entries_zeroRange {p : HTuple.Profile} {M : Type*} [AddCommMonoid M]
    (ns : HTuple Nat p) (f : FinHTuple ns → M) :
    ∑ idx ∈ (NumLean.entries ((0 : HTuple Nat p)...ns)).toFinset, f (ofEntry idx) =
      ∑ i : FinHTuple ns, f i := by
  rw [sum_zeroRange_eq_fin ns (fun j => f (ofEntry j))]
  exact Fintype.sum_equiv (equivFin ns).symm _ _ fun _ => rfl

/-- A loop sum over the entries of `0...ns`, read as index tuples (`FinHTuple.ofEntry`), is the
sum over the index type `FinHTuple ns`. -/
theorem sum_map_entries_ofEntry {p : HTuple.Profile} {M : Type*} [AddCommMonoid M]
    (ns : HTuple Nat p) (f : FinHTuple ns → M) :
    ((NumLean.entries ((0 : HTuple Nat p)...ns)).map fun a => f (ofEntry a)).sum =
      ∑ i : FinHTuple ns, f i := by
  rw [← sum_entries_zeroRange,
    ← List.sum_toFinset _ (LawfulFold.entries_nodup.{0, 0, 0} ((0 : HTuple Nat p)...ns))]

theorem length_entries_zeroRange {p : HTuple.Profile} (ns : HTuple Nat p) :
    (NumLean.entries ((0 : HTuple Nat p)...ns)).length = ns.numel := by
  have h := sum_map_entries_zeroRange ns (fun _ => (1 : ℕ))
  simpa using h

end EntriesZeroRange

end FinHTuple

namespace Fold

/-- Entry-indexed finite view of a zero-origin HTuple range.

This gives an immediate ordered bridge from `Fold.fold (0...shape)` to `Fin.foldl`.  The view is
entry-indexed; a later refinement should expose the closed-form row-major map
`(FinHTuple.equivFin shape).symm`. -/
def finViewZeroHTuple {p : HTuple.Profile} (shape : HTuple Nat p)
    [DecidableEq {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...shape)}] :
    Fold.FinRangeView ((0 : HTuple Nat p)...shape) :=
  Fold.FinRangeView.ofEntries

theorem fold_zeroHTuple_eq_fin_foldl {p : HTuple.Profile} (shape : HTuple Nat p)
    [DecidableEq {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...shape)}]
    {β : Type u} (init : β)
    (f : (idx : HTuple Nat p) → idx ∈ ((0 : HTuple Nat p)...shape) → β → β) :
    Fold.fold ((0 : HTuple Nat p)...shape) init f =
      Fin.foldl (finViewZeroHTuple shape).size
        (fun acc i => f ((finViewZeroHTuple shape).fromFin i)
          ((finViewZeroHTuple shape).mem_fromFin i) acc)
        init :=
  (finViewZeroHTuple shape).fold_eq_fin_foldl init f

end Fold

end NumLean
