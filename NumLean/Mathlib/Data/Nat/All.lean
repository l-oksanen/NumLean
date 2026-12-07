/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public section

/-!
# Stack-safe bounded quantifiers via `Nat.all`

`Nat.all` runs as the tail-recursive `allTR`, unlike a recursion that builds a proof term of depth
`n`, so deciding `∀ i : Fin n, p i` through it is stack-safe. Core's `Nat.decidableForallFin`
already provides the instance; `Nat.all_eq_true_iff_forall_fin` relates the `Bool` check to it, and
`Nat.decideForallFin` is the decision by the `Nat.all` loop, for checks that must run unboxed.
-/

namespace Nat

/-- A stack-safe Boolean check for a bounded universal quantifier.

`Nat.all` runs as the tail-recursive `allTR`. The `Decidable (∀ i : Fin n, p i)` instance builds a
proof of depth `n` in its logical definition, and only core's `@[csimp]` replacement makes it
stack-safe at run time. This lemma relates the `Bool` check `Nat.all` to that quantifier. -/
theorem all_eq_true_iff_forall_fin {n : Nat} (p : Fin n → Prop)
    [∀ i, Decidable (p i)] :
    Nat.all n (fun i hi => decide (p ⟨i, hi⟩)) = true ↔ ∀ i, p i := by
  rw [Nat.all_eq_finRange_all]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i
    simpa using h i (by simp)
  · intro h i _
    simpa using h i

/-- `∀ i : Fin n, p i` decided by the `Nat.all` loop. Core's `Nat.decidableForallFin` is also
stack-safe, but at run time it calls `p` through a closure (boxed index, boxed answer) and costs
about six times as much per element on a packed-array check (`Bucketed.mk?`, `Bucketed.mkLinear?`); inlined here, the
loop is specialised to `p` at the call site, with unboxed reads. -/
@[inline] def decideForallFin (n : Nat) (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∀ i, p i) :=
  decidable_of_iff _ (all_eq_true_iff_forall_fin p)

end Nat
