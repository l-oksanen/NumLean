module

public import NumLean.Data.Vector
public import NumLean.Data.HTuple.RangeIterator
public meta import NumLean.Data.HTuple.Basic
public meta import NumLean.Data.HTuple.RangeIterator

@[expose] public section

/-! Vector ranges (`Vector.Range`) were removed in favour of HTuple ranges, so this file keeps the
Vector order examples and checks the rank-3 range and its `.enum` over `HTuple Nat`. -/

open NumLean

namespace Tests.VectorRangeIterators

abbrev Rank3 := HTuple.Profile.prod .leaf (.prod .leaf .leaf)

#guard (Id.run do
    let mut n := 0
    for _ in (0 : HTuple Nat Rank3)...h(2, 2, 2) do
      n := n + 1
    pure n) = 8

#guard (Id.run do
    let mut n := 0
    for _ in ((0 : HTuple Nat Rank3)...h(2, 2, 2)).enum do
      n := n + 1
    pure n) = 8

example : (Vector.ofFn (fun _ : Fin 3 => 0) : Vector Nat 3) ≤ₑ Vector.ofFn (fun _ : Fin 3 => 1) := by
  intro i
  simp

example : (Vector.ofFn (fun _ : Fin 2 => 0) : Vector Nat 2) <ₑ Vector.ofFn (fun _ : Fin 2 => 1) := by
  intro i
  simp

example : (Vector.ofFn (fun i : Fin 2 => i.1) : Vector Nat 2) ≤ˡ Vector.ofFn (fun i : Fin 2 => i.1) := by
  left
  rfl

example : (Vector.ofFn (fun i : Fin 2 => i.1) : Vector Nat 2) ≤ᶜ Vector.ofFn (fun i : Fin 2 => i.1) := by
  left
  rfl

end Tests.VectorRangeIterators
