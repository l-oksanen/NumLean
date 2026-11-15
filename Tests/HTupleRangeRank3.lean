module

public import NumLean.Data.Vector
public import NumLean.Data.HTuple.RangeIterator
public meta import NumLean.Index.HTuple
public meta import NumLean.Index.HTupleLemmas
public meta import NumLean.Index.HTupleNotation
public meta import NumLean.Index.HTuple.Refines
public meta import NumLean.Index.Internal.Descriptor
public meta import NumLean.Index.Range
public meta import NumLean.Index.RangeLemmas
public meta import NumLean.Data.HTuple.RangeIterator

@[expose] public section

/-! The rank-3 `HTuple` range `(0 : HTuple Nat Rank3)...h(2, 2, 2)` and its `.enum` (iteration counts),
and the `Vector` order notation examples (`≤ₑ`, `<ₑ`, `≤ˡ`, `≤ᶜ`). -/

open NumLean

namespace Tests.HTupleRangeRank3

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

end Tests.HTupleRangeRank3
