/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Range.HTupleLemmas

@[expose] public section

namespace NumLean
namespace Tests
namespace FoldFin

example {p : HTuple.Profile} {idx shape : HTuple Nat p} :
    idx ∈ ((0 : HTuple Nat p)...shape) ↔ idx <ₑ shape := by
  simp

example {idx hi : Nat} :
    (HTuple.leaf idx) ∈ ((0 : HTuple Nat .leaf)...HTuple.leaf hi) ↔ idx < hi := by
  simp [Std.Rco.mem_iff]

example {α : Type u} [LE α] [LT α] {p q : HTuple.Profile}
    {idx₀ lo₀ hi₀ : HTuple α p} {idx₁ lo₁ hi₁ : HTuple α q} :
    (HTuple.prod idx₀ idx₁) ∈
      ((HTuple.prod lo₀ lo₁)...(HTuple.prod hi₀ hi₁) : Std.Rco (HTuple α (.prod p q))) ↔
        idx₀ ∈ (lo₀...hi₀ : Std.Rco (HTuple α p)) ∧
          idx₁ ∈ (lo₁...hi₁ : Std.Rco (HTuple α q)) := by
  simp

example (n : Nat) : (Fold.finViewNat 0 n).size = n := rfl

example (n : Nat) (i : Fin n) : (Fold.finViewNat 0 n).fromFin i = i := by
  simp [Fold.finViewNat, Fold.FinRangeView.fromFin]
  rfl

example (n : Nat) (i : Fin n) :
    (Fold.finViewNat 0 n).toFin ((Fold.finViewNat 0 n).fromFin i)
      ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin (Fold.finViewNat 0 n)) i) = i := by
  exact (NumLean.Fold.FinRangeView.Lemmas.toFin_fromFin (Fold.finViewNat 0 n)) i

example (n : Nat) (i : Nat) (h : i ∈ (0...n : Std.Rco Nat)) :
    (Fold.finViewNat 0 n).fromFin ((Fold.finViewNat 0 n).toFin i h) = i := by
  simp

example (n : Nat) (init : β)
    (f : (i : Nat) → i ∈ (0...n : Std.Rco Nat) → β → β) :
    Fold.fold (0...n : Std.Rco Nat) init f =
      Fin.foldl (Fold.finViewNat 0 n).size
        (fun acc i => f ((Fold.finViewNat 0 n).fromFin i)
          ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin (Fold.finViewNat 0 n)) i) acc)
        init := by
  rw [Fold.fold_nat_eq_fin_foldl]

example (lo hi : Nat) : (Fold.finViewNat lo hi).size = hi - lo := rfl

example (lo hi : Nat) (i : Fin (hi - lo)) :
    (Fold.finViewNat lo hi).fromFin i = lo + i := rfl

example (lo hi : Nat) (init : β)
    (f : (i : Nat) → i ∈ (lo...hi : Std.Rco Nat) → β → β) :
    Fold.fold (lo...hi : Std.Rco Nat) init f =
      Fin.foldl (Fold.finViewNat lo hi).size
        (fun acc i => f ((Fold.finViewNat lo hi).fromFin i)
          ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin (Fold.finViewNat lo hi)) i) acc)
        init := by
  rw [Fold.fold_nat_eq_fin_foldl]

example (n : Nat) :
    ∑ a ∈ (NumLean.entries (0...n : Std.Rco Nat)).toFinset, a.1 =
      ∑ i : Fin n, (i : Nat) := by
  set_option backward.isDefEq.respectTransparency false in
    simpa [Fold.finViewNat, Fold.FinRangeView.fromFin] using
      Fold.FinRangeView.Lemmas.sum_entries_eq_fin_sum (Fold.finViewNat.{0} 0 n) (fun a => (a.1 : Nat))

example (n : Nat) :
    ∏ a ∈ (NumLean.entries (0...n : Std.Rco Nat)).toFinset, (a.1 + 1) =
      ∏ i : Fin n, ((i : Nat) + 1) := by
  set_option backward.isDefEq.respectTransparency false in
    simpa [Fold.finViewNat, Fold.FinRangeView.fromFin] using
      (NumLean.Fold.FinRangeView.Lemmas.prod_entries_eq_fin_prod (Fold.finViewNat.{0} 0 n)) (fun a => (a.1 : Nat) + 1)

example (n : Nat) :
    Fold.fold (0...n : Std.Rco Nat) 0 (fun i _h acc => acc + i) =
      0 + ∑ i : Fin n, (i : Nat) := by
  set_option backward.isDefEq.respectTransparency false in
    simpa [Fold.finViewNat, Fold.FinRangeView.fromFin] using
      Fold.FinRangeView.Lemmas.fold_eq_fin_sum (Fold.finViewNat 0 n) 0 (fun i _ => i)

example (n : Nat) :
    Fold.fold (0...n : Std.Rco Nat) 1 (fun i _h acc => acc * (i + 1)) =
      1 * (∏ i : Fin n, ((i : Nat) + 1)) := by
  set_option backward.isDefEq.respectTransparency false in
    simpa [Fold.finViewNat, Fold.FinRangeView.fromFin] using
      (NumLean.Fold.FinRangeView.Lemmas.fold_eq_fin_prod (Fold.finViewNat 0 n)) 1 (fun i _ => i + 1)

example (lo hi : Int) (init : β)
    (f : (i : Int) → i ∈ (lo...hi : Std.Rco Int) → β → β) :
    Fold.fold (lo...hi : Std.Rco Int) init f =
      Fin.foldl (Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco Int))).size
        (fun acc i => f
          ((Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco Int))).fromFin i)
          ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin (Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco Int)))) i) acc)
        init :=
  Fold.fold_eq_fin_foldl_of_entries (xs := (lo...hi : Std.Rco Int)) init f

example (lo hi : Nat) (init : β)
    (f : (i : Nat) → i ∈ (lo...hi : Std.Rco Nat) → β → β) :
    Fold.fold (lo...hi : Std.Rco Nat) init f =
      Fin.foldl (Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco Nat))).size
        (fun acc i => f ((Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco Nat))).fromFin i)
          ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin (Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco Nat)))) i) acc)
        init := by
  let view := Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco Nat))
  change Fold.fold (lo...hi : Std.Rco Nat) init f =
    Fin.foldl view.size (fun acc i => f (view.fromFin i) ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin view) i) acc) init
  exact Fold.fold_eq_fin_foldl_of_entries (xs := (lo...hi : Std.Rco Nat)) init f

example (lo hi : Nat × Nat) (init : β)
    (f : (x : Nat × Nat) → x ∈ (lo...hi : Std.Rco (Nat × Nat)) → β → β)
    [DecidableEq {x : Nat × Nat // x ∈ (lo...hi : Std.Rco (Nat × Nat))}] :
    Fold.fold (lo...hi : Std.Rco (Nat × Nat)) init f =
      Fin.foldl (Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco (Nat × Nat)))).size
        (fun acc i => f
          ((Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco (Nat × Nat)))).fromFin i)
          ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin (Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco (Nat × Nat))))) i) acc)
        init :=
  Fold.fold_eq_fin_foldl_of_entries (xs := (lo...hi : Std.Rco (Nat × Nat))) init f

example {p : HTuple.Profile} (shape : HTuple Nat p) (init : β)
    (f : (idx : HTuple Nat p) → idx ∈ ((0 : HTuple Nat p)...shape) → β → β)
    [DecidableEq {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...shape)}] :
    Fold.fold ((0 : HTuple Nat p)...shape) init f =
      Fin.foldl (Fold.FinRangeView.ofEntries (xs := ((0 : HTuple Nat p)...shape))).size
        (fun acc i => f
          ((Fold.FinRangeView.ofEntries (xs := ((0 : HTuple Nat p)...shape))).fromFin i)
          ((NumLean.Fold.FinRangeView.Lemmas.mem_fromFin (Fold.FinRangeView.ofEntries (xs := ((0 : HTuple Nat p)...shape)))) i) acc)
        init :=
  Fold.fold_eq_fin_foldl_of_entries (xs := ((0 : HTuple Nat p)...shape)) init f

example {p q : HTuple.Profile}
    (lo₀ hi₀ : HTuple Nat p) (lo₁ hi₁ : HTuple Nat q) (init : β)
    (f : (idx : HTuple Nat (.prod p q)) →
      idx ∈ ((lo₀.prod lo₁)...(hi₀.prod hi₁) : Std.Rco (HTuple Nat (.prod p q))) →
      β → β) :
    Fold.fold ((lo₀.prod lo₁)...(hi₀.prod hi₁) : Std.Rco (HTuple Nat (.prod p q))) init f =
      Fold.fold ((lo₀, lo₁)...(hi₀, hi₁) : Std.Rco (HTuple Nat p × HTuple Nat q)) init
        fun idx hidx acc =>
          f (idx.1.prod idx.2) ((HTuple.Range.prodRangeIso lo₀ hi₀ lo₁ hi₁).toEquiv ⟨idx, hidx⟩).2 acc := by
  rw [HTuple.Range.fold_prod_eq_pair]

end FoldFin
end Tests
end NumLean
