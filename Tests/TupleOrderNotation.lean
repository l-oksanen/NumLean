module

public import NumLean.Data.HTuple.Order

@[expose] public section

open NumLean

namespace Tests.TupleOrderNotation

open NumLean

example : (HTuple.leaf 0 : HTuple Nat .leaf) <ˡ HTuple.leaf 1 := by
  change ([0] : List Nat) < [1]
  decide

example : (HTuple.leaf 0 : HTuple Nat .leaf) ≤ˡ HTuple.leaf 0 := by
  left
  rfl

example : (HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) : HTuple Nat (HTuple.Profile.prod .leaf .leaf)) <ₗ
    HTuple.prod (HTuple.leaf 0) (HTuple.leaf 2) := by
  change ([1, 0] : List Nat) < [2, 0]
  decide

example : (HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) : HTuple Nat (HTuple.Profile.prod .leaf .leaf)) ≤ₗ
    HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) := by
  left
  rfl

example : (HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) : HTuple Nat (HTuple.Profile.prod .leaf .leaf)) <ₑ
    HTuple.prod (HTuple.leaf 1) (HTuple.leaf 2) := by
  simp

example : (HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) : HTuple Nat (HTuple.Profile.prod .leaf .leaf)) ≤ₑ
    HTuple.prod (HTuple.leaf 0) (HTuple.leaf 2) := by
  simp

end Tests.TupleOrderNotation
