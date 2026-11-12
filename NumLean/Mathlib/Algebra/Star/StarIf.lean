module

public import Mathlib.Algebra.Star.Basic

@[expose] public section

namespace NumLean

/-- The operand of a GEMM with conjugation flag `c`: `star x` when `c` is set, `x` otherwise. At a
scalar with trivial `star` the flag changes nothing. -/
def starIf {α : Type*} [Star α] (c : Bool) (x : α) : α :=
  if c then star x else x

@[simp] theorem starIf_false {α : Type*} [Star α] (x : α) : starIf false x = x := rfl

@[simp] theorem starIf_true {α : Type*} [Star α] (x : α) : starIf true x = star x := rfl

end NumLean
