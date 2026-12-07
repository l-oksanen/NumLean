/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Fold
public import NumLean.Mathlib.Data.List.Fold
public import Mathlib.Data.List.FinRange
public import Batteries.Data.Fin.Fold
public import Batteries.Data.List.Lemmas

/-!
# Ranges of a fold: native steps and finite views

* The classes `RcoNativeStep α` (an executable step on `Std.Rco α`, with a measure for termination
  only) and `LawfulRcoNativeStep`, and the reference enumeration `rcoNativeEntriesFrom`,
  `rcoNativeEntries` that follows the same steps.
* `Fold.FinRangeView xs`, a folded range as a finite range (an equivalence of the members of `xs`
  with `Fin size` whose inverse lists the entries), with `fromFin`, `toFin`, `fold_eq_fin_foldl`
  (its defining law) and the fallback view `ofEntries`.
* `Fin.ofMem i h`, the index `i ∈ 0...n` of a loop over a `Nat` range as a `Fin n`.

The `Fold` instances of `Std.Rco α` (`instFoldEntriesRcoNative`, `instFoldRcoNative`,
`instLawfulFoldRcoNative`, the run-time loop `foldRcoNativeLoop`) and the `RcoNativeStep` instances
for `Nat`, `Int`, `UInt64`, `USize`, `Int64` and `Int32` are in `NumLean/Loop/Internal/RcoNative.lean`. The laws of
`FinRangeView` (`toFin_fromFin`, `fold_eq_fin_prod`, …), the view `finViewNat` of `lo...hi` and
`Fin.equivZeroRange` are in `NumLean/Loop/RangeLemmas.lean`.
-/

@[expose] public section

namespace NumLean

/-- The laws of the machine prefix of a native-step range (`RcoNativeStep.hasFast`): the loop from
`i` below `upper` first visits `ofFast i j` for the machine counters `j` of
`[fastLower i upper, fastUpper i upper)`, in order, and then goes on from `fastRest i upper`. -/
structure RcoNativeFastLaws {α : Type u} [LE α] [LT α] (next : α → α)
    (fastLower fastUpper : α → α → UInt64) (ofFast : α → UInt64 → α) (fastRest : α → α → α)
    (fastDone : α → α → Bool) : Prop where
  ofFast_lower : ∀ i upper, fastLower i upper < fastUpper i upper →
    ofFast i (fastLower i upper) = i
  ofFast_lt : ∀ i upper j, fastLower i upper ≤ j → j < fastUpper i upper → ofFast i j < upper
  ofFast_succ : ∀ i upper j, fastLower i upper ≤ j → j < fastUpper i upper →
    j + 1 < fastUpper i upper → ofFast i (j + 1) = next (ofFast i j)
  fastRest_of_lt : ∀ i upper, fastLower i upper < fastUpper i upper →
    fastRest i upper = next (ofFast i (fastUpper i upper - 1))
  fastRest_of_not_lt : ∀ i upper, ¬ fastLower i upper < fastUpper i upper → fastRest i upper = i
  not_lt_of_fastDone : ∀ i upper, fastDone i upper = true → ¬ fastRest i upper < upper
  le_ofFast : ∀ lower i upper j, lower ≤ i → fastLower i upper ≤ j → j < fastUpper i upper →
    lower ≤ ofFast i j

/-- Native stepping support for half-open ranges.

The executable loop uses `next`; `measure` and its laws are only for termination proofs.

**Machine prefix.** A type whose counter is a boxed object (`Nat`) can run the first part of a loop
on a `UInt64` counter: with `hasFast := true`, the compiled loop from `i` below `upper`
(`foldRcoNativeLoopImpl`) runs the machine counters `j` of `[fastLower i upper, fastUpper i upper)`
with the element `ofFast i j`, and then the ordinary loop from `fastRest i upper` (skipped when
`fastDone i upper`); `fast_laws` says that this visits the same elements in the same order. The
defaults (`hasFast := false`) leave the ordinary loop. -/
class RcoNativeStep (α : Type u) [LE α] [LT α] where
  next : α → α
  measure : Std.Rco α → α → Nat
  le_refl : ∀ a : α, a ≤ a
  lower_le_next : ∀ {xs : Std.Rco α} {i : α}, xs.lower ≤ i → i < xs.upper → xs.lower ≤ next i
  measure_next_lt : ∀ {xs : Std.Rco α} {i : α}, i < xs.upper → measure xs (next i) < measure xs i
  lt_next : ∀ {i j : α}, i < j → i < next i
  next_le_of_lt : ∀ {i j : α}, i < j → next i ≤ j
  hasFast : Bool := false
  fastLower : α → α → UInt64 := fun _ _ => 0
  fastUpper : α → α → UInt64 := fun _ _ => 0
  ofFast : α → UInt64 → α := fun i _ => i
  fastRest : α → α → α := fun i _ => i
  fastDone : α → α → Bool := fun _ _ => false
  fast_laws : hasFast = true →
    RcoNativeFastLaws next fastLower fastUpper ofFast fastRest fastDone := by intro h; cases h

attribute [always_inline, inline] RcoNativeStep.hasFast RcoNativeStep.fastLower
  RcoNativeStep.fastUpper RcoNativeStep.ofFast RcoNativeStep.fastRest RcoNativeStep.fastDone

attribute [always_inline, inline] RcoNativeStep.next

/-- Reference enumeration for native-step ranges, starting from `i`.

This follows the same step relation as the executable loop. The `measure` recursion is only for
termination and is erased from runtime code. -/
def rcoNativeEntriesFrom {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (i : α) (hlo : xs.lower ≤ i) : List {a : α // a ∈ xs} :=
  if hhi : i < xs.upper then
    ⟨i, by exact ⟨hlo, hhi⟩⟩ ::
      rcoNativeEntriesFrom xs (RcoNativeStep.next i) (RcoNativeStep.lower_le_next hlo hhi)
  else
    []
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

/-- Reference enumeration for native-step half-open ranges. -/
def rcoNativeEntries {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) : List {a : α // a ∈ xs} :=
  rcoNativeEntriesFrom xs xs.lower (RcoNativeStep.le_refl xs.lower)

/-- Lawful native stepping support for half-open ranges. -/
class LawfulRcoNativeStep (α : Type u) [LE α] [LT α] [DecidableLT α]
    [RcoNativeStep α] : Prop where
  mem_entries : ∀ {xs : Std.Rco α} {a : α}, (h : a ∈ xs) →
    ⟨a, h⟩ ∈ rcoNativeEntries xs
  entries_nodup : ∀ xs : Std.Rco α, (rcoNativeEntries xs).Nodup

namespace Fold

/-- A folded range viewed as a finite range.

The executable fold still ranges over `xs`; this structure exposes a stable finite-index API for
proofs and user-facing theorems: an equivalence of the members of `xs` with `Fin size` whose inverse
lists the entries in order (`entries_eq`). `fromFin`, `toFin` and their laws are derived from `equiv`.
-/
structure FinRangeView {ρ : Type u} {α : Type v} {d : Membership α ρ}
    [FoldEntries ρ α d] [Fold ρ] [LawfulFold ρ α d] (xs : ρ) where
  size : Nat
  equiv : {a : α // a ∈ xs} ≃ Fin size
  entries_eq : NumLean.entries xs = (List.finRange size).map equiv.symm

namespace FinRangeView

variable {ρ : Type u} {α : Type v} {d : Membership α ρ}
    [FoldEntries ρ α d] [Fold ρ] [LawfulFold ρ α d] {xs : ρ}

/-- The `i`-th member of the range. -/
def fromFin (view : FinRangeView xs) (i : Fin view.size) : α := (view.equiv.symm i).1

theorem Lemmas.mem_fromFin (view : FinRangeView xs) (i : Fin view.size) : view.fromFin i ∈ xs :=
  (view.equiv.symm i).2

open NumLean.Fold.FinRangeView.Lemmas

/-- The position of a member of the range. -/
def toFin (view : FinRangeView xs) (a : α) (h : a ∈ xs) : Fin view.size := view.equiv ⟨a, h⟩

theorem Lemmas.fold_eq_fin_foldl {β : Type w} (view : FinRangeView xs) (init : β)
    (f : (a : α) → a ∈ xs → β → β) :
    Fold.fold xs init f =
      Fin.foldl view.size
        (fun acc i => f (view.fromFin i) ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin view) i) acc)
        init := by
  rw [LawfulFold.fold_eq_foldl (xs := xs) (init := init) (f := f)]
  rw [view.entries_eq]
  rw [Fin.foldl_eq_foldl_finRange]
  simp only [List.foldl_map]
  rfl

/-- Every lawful fold has a canonical finite view by indexing into its concrete `entries` list.

This is a fallback view: it is always order-correct, but `fromFin` is list-index based.  Prefer a
domain-specific view when a simple closed form such as `lo + i` or row-major unflattening is
available. -/
def ofEntries [DecidableEq {a : α // a ∈ xs}] : FinRangeView xs where
  size := (NumLean.entries xs).length
  equiv :=
    { toFun := fun a => ⟨(NumLean.entries xs).idxOf a, by
        rw [List.idxOf_lt_length_iff]
        exact LawfulFold.mem_entries (xs := xs) a.2⟩
      invFun := fun i => (NumLean.entries xs).get i
      left_inv := fun a =>
        List.idxOf_get (List.idxOf_lt_length_iff.2 (LawfulFold.mem_entries (xs := xs) a.2))
      right_inv := fun i => Fin.ext (List.get_idxOf (LawfulFold.entries_nodup (xs := xs)) i) }
  entries_eq := by
    let entries := NumLean.entries xs
    change entries = (List.finRange entries.length).map fun i => entries.get i
    simp [List.get_eq_getElem]

end FinRangeView

end Fold

/-- The index `i` of a loop over `0...n` (`for_all_fast h : i in 0...n`, with `h : i ∈ 0...n`) as a
`Fin n`: the same number, for `x[i, j]`, `i.succ`, `i.rev` and the `Fin`-indexed helpers. Its
value is `i` (`Fin.val_ofMem`). -/
@[inline] def _root_.Fin.ofMem {n : Nat} (i : Nat) (h : i ∈ (0...n : Std.Rco Nat)) : Fin n :=
  ⟨i, (Std.Rco.mem_iff.mp h).2⟩

end NumLean
