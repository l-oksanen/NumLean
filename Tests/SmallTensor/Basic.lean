/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor

@[expose] public section

/-!
Checks of `SmallTensor` (`NumLean/SmallTensor/Basic.lean`): generic code elaborates with only
`[SmallTensorOps R Rs]`, the `ℝ` instance is found, and `SmallTensor` is a non-reducible `def`.
-/

namespace NumLean.Tests.SmallTensorBasic

open NumLean Tensor

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

example (x : SmallTensor R s) (i : FinHTuple s) : R := x[i]

example (x : SmallTensor R s) : SmallTensor R s := SmallTensor.ofFn fun i => x[i]

example (x y : SmallTensor R s) (h : ∀ i : FinHTuple s, x[i] = y[i]) : x = y := SmallTensor.Lemmas.ext h

example (x y : SmallTensor R s) (h : ∀ i : FinHTuple s, x[i] = y[i]) : x = y := by ext i; exact h i

example (f : FinHTuple s → R) (i : FinHTuple s) : (SmallTensor.ofFn f : SmallTensor R s)[i] = f i := by
  simp

example (x : SmallTensor R s) : SmallTensor.ofFn (fun i => x[i]) = x := by simp

end Generic

section Real

#synth SmallTensorOps ℝ _

example : ℝ^⟦3⟧ = (FinHTuple h(3) → ℝ) := rfl

example : True := by
  fail_if_success
    have : ℝ^⟦3⟧ = (FinHTuple h(3) → ℝ) := by with_reducible rfl
  trivial

example (x : ℝ^⟦3⟧) : SmallTensor.ofFn (fun i => x[i]) = x := rfl

example (f : FinHTuple h(2, 2) → ℝ) (i : FinHTuple h(2, 2)) :
    (SmallTensor.ofFn f : ℝ^⟦2, 2⟧)[i] = f i := rfl

example (x : ℝ^⟦3⟧) : (SmallTensor.ofFn (fun i => x[i]) : ℝ^⟦3⟧)[1] = x[1] := rfl

end Real

end NumLean.Tests.SmallTensorBasic
