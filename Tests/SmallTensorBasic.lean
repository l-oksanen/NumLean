module

public import NumLean.Data.SmallTensor

@[expose] public section

/-!
Checks of `SmallTensor` (`NumLean/Data/SmallTensor/Basic.lean`): generic code elaborates with only
`[SmallTensorOps R Rs]`, the `ℝ` instance is found, and `SmallTensor` is a non-reducible `def`.
-/

namespace NumLean.Tests.SmallTensorBasic

open NumLean Tensor

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

example (x : SmallTensor R s) (i : FinHTuple s) : R := x[i]

example (x : SmallTensor R s) : SmallTensor R s := SmallTensor.ofFn fun i => x[i]

example (x y : SmallTensor R s) (h : ∀ i : FinHTuple s, x[i] = y[i]) : x = y := SmallTensor.ext h

example (x y : SmallTensor R s) (h : ∀ i : FinHTuple s, x[i] = y[i]) : x = y := by ext i; exact h i

example (f : FinHTuple s → R) (i : FinHTuple s) : (SmallTensor.ofFn f : SmallTensor R s)[i] = f i := by
  simp

example (x : SmallTensor R s) : SmallTensor.ofFn (fun i => x[i]) = x := by simp

end Generic

section Real

#synth SmallTensorOps ℝ _

example : SmallTensor ℝ h(3) = (FinHTuple h(3) → ℝ) := rfl

example : True := by
  fail_if_success
    have : SmallTensor ℝ h(3) = (FinHTuple h(3) → ℝ) := by with_reducible rfl
  trivial

example (x : SmallTensor ℝ h(3)) : SmallTensor.ofFn (fun i => x[i]) = x := rfl

example (f : FinHTuple h(2, 2) → ℝ) (i : FinHTuple h(2, 2)) :
    (SmallTensor.ofFn f : SmallTensor ℝ h(2, 2))[i] = f i := rfl

example (x : SmallTensor ℝ h(3)) : (SmallTensor.ofFn (fun i => x[i]) : SmallTensor ℝ h(3))[1] = x[1] := rfl

end Real

end NumLean.Tests.SmallTensorBasic
