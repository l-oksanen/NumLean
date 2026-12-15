/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-! Helpers shared by the layout and kernel tests: deterministic pseudo-random tensors
(`rand`, `mkFloat`), the strided and rank-0 layout constructors (`s1`, `at0`) with their
injectivity proofs, and the list of flat offsets of a layout (`refOffsets`, `offsets`). -/

@[expose] public section

namespace NumLean.Tests.Util

open NumLean Tensor

/-- Deterministic pseudo-random values in `[-1, 1)`. -/
def rand (seed i : Nat) : Float :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

def mkFloat (n seed : Nat) : Tensor Float (Fin n) :=
  Tensor.ofFn fun i => rand seed i.val

/-- `i ↦ off + i * inc` on `h(len)` inside `h(n)`. -/
abbrev s1 (len n off inc : Nat) (h : off + len * inc ≤ n ∧ inc ≠ 0 := by decide) :
    Layout h(len) h(n) :=
  FinHTupleMap.strided1D off inc h

theorem injective_s1 {len n off inc : Nat} (h : off + len * inc ≤ n ∧ inc ≠ 0) :
    (s1 len n off inc h).Injective :=
  FinHTupleMap.Lemmas.injective_strided1D off inc h

/-- `() ↦ off` on the rank-0 shape. -/
def at0 (n off : Nat) (h : off < n := by omega) : Layout h() h(n) :=
  FinHTupleMap.const h() h(n) h(off) (by simpa using h)

theorem injective_rank0 {n : Nat} (f : Layout h() h(n)) : f.Injective := by
  intro ⟨.unit, _⟩ ⟨.unit, _⟩ _
  rfl

/-- The flat offsets of a layout with offset `off` and the axes `(extent, stride)` in row-major
axis order, outer axes first. -/
def refOffsets (off : Nat) : List (Nat × Nat) → List Nat
  | [] => [off]
  | (e, s) :: axes => (List.range e).flatMap fun i => refOffsets (off + i * s) axes

/-- The flat offsets of a layout, from `refOffsets`. -/
def offsets {r : Rank} {shape : Shape r} {n : Nat} (map : Layout shape h(n)) : List Nat :=
  refOffsets map.offset.toScalar (shape.toList.zip (map.stride.toList.map (·.toScalar)))

/-- Fails the test with `test failed: <name>` unless `ok` holds. -/
def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"test failed: {name}"

/-- The run-time body of `hasCode`. -/
unsafe def hasCodeImpl (t : Trunc KernelLang.HasCode) : BaseIO Bool :=
  return match t.unquot with | .yes => true | .no => false

/-- The answer of `KernelOps.compiled`, which depends on the process: an action. -/
@[implemented_by hasCodeImpl]
opaque hasCode (t : Trunc KernelLang.HasCode) : BaseIO Bool

end NumLean.Tests.Util
