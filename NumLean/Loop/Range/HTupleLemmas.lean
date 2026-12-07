/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.FinHTuple
public import NumLean.Index.FinHTupleLemmas
public import NumLean.Index.Internal.Descriptor
public import NumLean.Loop.Range.HTupleLoops
public import NumLean.Loop.Internal.HTupleEntries
public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas
public import NumLean.Index.Internal.LayoutInjective
public import NumLean.Index.Internal.LayoutRange
public import NumLean.Index.TensorIndexTypeInstances
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Intervals

/-!
# Lemmas on zero-origin `HTuple` ranges

The row-major equivalences `FinHTuple.zeroRangeEquivFin` and `zeroRangeEquivNatRange` between
`FinHTuple ns` and the zero-origin range `0...ns`, and the sums over its entries
(`sum_entries_zeroRange`, `sum_map_entries_ofEntry`, `length_entries_zeroRange`), and the order of the entries
(`HTuple.Lemmas.entries_rowMajorIndex`: the entries of `0...ns` have the row-major positions `0, 1, …`;
`FinHTuple.Lemmas.entries_map_ofEntry`: as index tuples they are `fromFin 0, fromFin 1, …`;
`FinHTuple.Lemmas.foldl_entries_eq_fin_foldl`: a left fold over them is the left fold over the row-major
positions). It serves
`NumLean/Loop/Range/HTuple.lean` and the bounded tuples of `NumLean/Index/FinHTuple.lean`.
-/

@[expose] public section

namespace NumLean

universe u

namespace FinHTuple

/-- Row-major equivalence between the zero-origin tuple range `0...ns` and flat finite indices. -/
def zeroRangeEquivFin {p : HTuple.Profile} (ns : HTuple Nat p) :
    {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)} ≃ Fin ns.numel :=
  (zeroRangeEquiv ns).trans (equivFin ns)

/-- Unordered range equivalence between a zero-origin tuple range and its row-major scalar range. -/
def zeroRangeEquivNatRange {p : HTuple.Profile} (ns : HTuple Nat p) :
    Fold.RangeEquiv
      ((0 : HTuple Nat p)...ns)
      (0...ns.numel : Std.Rco Nat) :=
  Fold.RangeEquiv.ofSubtypeEquivAll.{0, 0, 0, 0, 0, 0}
    ((zeroRangeEquivFin ns).trans (Fin.equivZeroRange ns.numel))

open Classical in
private theorem Lemmas.sum_zeroRange_eq_fin {p : HTuple.Profile} {M : Type u} [AddCommMonoid M]
    (ns : HTuple Nat p)
    (f : {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)} → M) :
    (∑ idx ∈ (NumLean.entries ((0 : HTuple Nat p)...ns)).toFinset, f idx) =
      ∑ i : Fin ns.numel,
        let idx := (equivFin ns).symm i
        f ⟨idx, val_mem_zero_shape idx⟩ := by
  classical
  let r : Std.Rco (HTuple Nat p) := (0 : HTuple Nat p)...ns
  let e := zeroRangeEquivFin ns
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
        have hfin : (equivFin ns).symm (e ⟨idx, hmem⟩) = zeroRangeEquiv ns ⟨idx, hmem⟩ := by
          simp [e, zeroRangeEquivFin]
        simp [hfin, zeroRangeEquiv, ofEntry]

open NumLean.FinHTuple.Lemmas

section EntriesZeroRange

open Classical

private theorem Lemmas.sum_map_entries_zeroRange {p : HTuple.Profile} {M : Type*} [AddCommMonoid M]
    (ns : HTuple Nat p) (g : {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)} → M) :
    ((NumLean.entries ((0 : HTuple Nat p)...ns)).map g).sum =
      ∑ i : Fin ns.numel,
        let idx := (equivFin ns).symm i
        g ⟨idx, val_mem_zero_shape idx⟩ := by
  rw [← sum_zeroRange_eq_fin,
    ← List.sum_toFinset _ (LawfulFold.entries_nodup.{0, 0, 0} ((0 : HTuple Nat p)...ns))]

/-- The sum of `f` over the entries of `0...ns`, read as index tuples, is the sum over the index
type `FinHTuple ns`. -/
theorem Lemmas.sum_entries_zeroRange {p : HTuple.Profile} {M : Type*} [AddCommMonoid M]
    (ns : HTuple Nat p) (f : FinHTuple ns → M) :
    ∑ idx ∈ (NumLean.entries ((0 : HTuple Nat p)...ns)).toFinset, f (ofEntry idx) =
      ∑ i : FinHTuple ns, f i := by
  rw [sum_zeroRange_eq_fin ns (fun j => f (ofEntry j))]
  exact Fintype.sum_equiv (equivFin ns).symm _ _ fun _ => rfl

/-- A loop sum over the entries of `0...ns`, read as index tuples (`FinHTuple.ofEntry`), is the
sum over the index type `FinHTuple ns`. -/
theorem Lemmas.sum_map_entries_ofEntry {p : HTuple.Profile} {M : Type*} [AddCommMonoid M]
    (ns : HTuple Nat p) (f : FinHTuple ns → M) :
    ((NumLean.entries ((0 : HTuple Nat p)...ns)).map fun a => f (ofEntry a)).sum =
      ∑ i : FinHTuple ns, f i := by
  rw [← sum_entries_zeroRange,
    ← List.sum_toFinset _ (LawfulFold.entries_nodup.{0, 0, 0} ((0 : HTuple Nat p)...ns))]

theorem Lemmas.length_entries_zeroRange {p : HTuple.Profile} (ns : HTuple Nat p) :
    (NumLean.entries ((0 : HTuple Nat p)...ns)).length = ns.numel := by
  have h := sum_map_entries_zeroRange ns (fun _ => (1 : ℕ))
  simpa using h

end EntriesZeroRange

end FinHTuple

/-- **The entries of `0...shape` have the row-major positions `0, 1, …, shape.numel - 1`, in this order**: the order
of `for_all i in 0...shape`. -/
theorem HTuple.Lemmas.entries_rowMajorIndex {p : HTuple.Profile} (shape : HTuple Nat p) :
    (NumLean.entries ((0 : HTuple Nat p)...shape)).map (fun x => x.1.rowMajorIndex shape)
      = List.range shape.numel :=
  HTuple.Internal.entries_rowMajorIndex shape

/-- **The entries of `0...ns`, as index tuples, are `fromFin 0, fromFin 1, …`.** -/
theorem FinHTuple.Lemmas.entries_map_ofEntry {p : HTuple.Profile} (ns : HTuple Nat p) :
    (NumLean.entries ((0 : HTuple Nat p)...ns)).map FinHTuple.ofEntry
      = (List.finRange ns.numel).map (IndexType.fromFin (I := FinHTuple ns)) := by
  have hinj : Function.Injective fun t : FinHTuple ns => (IndexType.toFin t).val := fun a b h => by
    rw [← IndexType.fromFin_toFin a, ← IndexType.fromFin_toFin b, Fin.ext h]
  refine List.map_injective_iff.2 hinj ?_
  refine List.map_map.trans (Eq.trans ?_ List.map_map.symm)
  refine (HTuple.Lemmas.entries_rowMajorIndex ns).trans ?_
  have h2 : ((fun t : FinHTuple ns => (IndexType.toFin t).val) ∘ IndexType.fromFin (I := FinHTuple ns))
      = fun k : Fin ns.numel => k.val := by
    funext k
    show (IndexType.toFin (IndexType.fromFin (I := FinHTuple ns) k)).val = k.val
    rw [IndexType.toFin_fromFin]
  rw [h2, List.map_coe_finRange_eq_range]

/-- **A left fold over the entries of `0...ns` is the left fold over the row-major positions**,
`Fin.foldl ns.numel (fun acc k => F acc (fromFin k)) init`. -/
theorem FinHTuple.Lemmas.foldl_entries_eq_fin_foldl {β : Type} {p : HTuple.Profile} (ns : HTuple Nat p)
    (F : β → FinHTuple ns → β) (init : β) :
    (NumLean.entries ((0 : HTuple Nat p)...ns)).foldl (fun acc j => F acc (FinHTuple.ofEntry j)) init
      = Fin.foldl ns.numel (fun acc k => F acc (IndexType.fromFin k)) init := by
  rw [Fin.foldl_eq_foldl_finRange]
  have h1 := List.foldl_map (f := FinHTuple.ofEntry (ns := ns)) (g := F)
    (l := NumLean.entries ((0 : HTuple Nat p)...ns)) (init := init)
  have h2 := List.foldl_map (f := IndexType.fromFin (I := FinHTuple ns)) (g := F)
    (l := List.finRange ns.numel) (init := init)
  rw [← h1, FinHTuple.Lemmas.entries_map_ofEntry, h2]

end NumLean
