module

@[expose] public section

/-!
# Stack-safe bounded quantifiers via `Nat.all`

`Nat.all` runs as the tail-recursive `allTR`, unlike a recursion that builds a proof term of depth
`n`, so deciding `∀ i : Fin n, p i` through it is stack-safe. Core's `Nat.decidableForallFin`
already provides the instance; `Nat.all_eq_true_iff_forall_fin` relates the `Bool` check to it.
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

end Nat
