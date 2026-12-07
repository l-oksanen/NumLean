/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# The kernel notation does not take Lean's syntax away

A token that a notation declares is a token of every file that imports it. The loop `for p@(e, a) in r[i] do …`
of the kernel notation was once declared with the token `@(`, and then Lean's own named patterns `e@(a, b)`
did not parse in a file that imports `NumLean`. This file pins that they do, next to the kernel loop that
uses the same characters.

The tokens that the kernel notation adds are `kernel%`, `kernel_fn`, `kcall%`, `for%`, `sum%`, `vec%`, `mat%`,
`syncgroup` and `derive_steps` (and the antiquotation heads of its categories). The names `group`, `grid`,
`shared`, `items`, `groups`, `out` and `rel` are not reserved: the last test uses them as Lean names.
-/

@[expose] public section

namespace NumLean.Tests.KernelTokens

open NumLean.KernelLang

/-- A named pattern with a parenthesis after the `@`. -/
def swapNamed (x : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=
  match x with
  | e@(a, b) => ((b, a), e)

example : swapNamed (1, 2) = ((2, 1), (1, 2)) := rfl

/-- A named pattern in a `fun` and nested. -/
def nested : Option (Nat × Nat) → Nat
  | some p@(a, _) => a + p.2
  | none => 0

example : nested (some (3, 4)) = 7 := rfl

/-- The kernel loop with a name for the item still parses. -/
def gatherNamed : ElemKernel .real := kernel% [x, back : rel[2]] =>
  let mut acc : real := 0
  for p@(e, _a) in back[gid] do
    acc := acc + x[p] + real(e)
  return acc

/-- The words of the kernel notation that are not reserved, as Lean names. -/
def words (group grid shared items groups out rel lid gid : Nat) : Nat :=
  group + grid + shared + items + groups + out + rel + lid + gid

example : words 1 1 1 1 1 1 1 1 1 = 9 := rfl

end NumLean.Tests.KernelTokens
