/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop

/-! Tests of the public `for_all_fast` lemmas of `NumLean/Loop/ForAllLemmas.lean`: a loop with two
mutable variables is reduced to the base loop (`forAllIn'_mprod₂_eq`) and then to a fold over
`List.range'` (`forAllIn'_rco_eq_foldl_range'`), with no name from `Loop/Internal/`. -/

@[expose] public section

namespace NumLean.Tests.ForAllLemmas

open NumLean

def sumCount (n : Nat) : Nat × Nat := Id.run do
  let mut s : Nat := 0
  let mut c : Nat := 0
  for_all_fast i in (0 : Nat)...n do
    s := s + i
    c := c + 1
  return (s, c)

#guard sumCount 4 = (6, 4)

example (n : Nat) : (sumCount n).2 = n := by
  simp only [sumCount, for_all_simp]
  rw [ForAllIn'.forAllIn'_mprod₂_eq, ForAllIn'.forAllIn'_rco_eq_foldl_range'
    (F := fun i (s : MProd Nat Nat) => ⟨s.1 + i, s.2 + 1⟩) (hf := fun _ _ _ => rfl)]
  suffices h : ∀ (l : List Nat) (s : MProd Nat Nat),
      (l.foldl (fun s a => (⟨s.1 + a, s.2 + 1⟩ : MProd Nat Nat)) s).2 = s.2 + l.length by
    simpa using h (List.range' 0 n) ⟨0, 0⟩
  intro l
  induction l with
  | nil => simp
  | cons a l ih => intro s; simp [ih]; omega

example (xs : Std.Rco Nat) :
    (LawfulForAllIn'.entries Unit xs).map Subtype.val = List.range' xs.lower (xs.upper - xs.lower) :=
  LawfulForAllIn'.entries_rco_nat xs

end NumLean.Tests.ForAllLemmas

namespace NumLean.Tests.ForAllLemmas

/-- `Fin.ofMem` (NumLeanAD gap G23): the index of a loop over `0...n` as a `Fin n`. -/
def sumRev (x : Nat → Nat) (n : Nat) : Nat := Id.run do
  let mut s : Nat := 0
  for_all_fast h : i in (0 : Nat)...n do
    s := s + x (Fin.ofMem i h).rev
  return s

#guard sumRev id 4 = 6

example (n i : Nat) (h : i ∈ (0 : Nat)...n) : (Fin.ofMem i h : Nat) = i := by simp

end NumLean.Tests.ForAllLemmas
