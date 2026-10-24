module

public import NumLean.Data.STensor

@[expose] public section

/-!
Checks of `STensor` (`NumLean/Data/STensor/Basic.lean`): generic code elaborates with only
`[STensorOps R Rs]`, the `ℝ` instance is found, and `STensor` is a non-reducible `def`.
-/

namespace NumLean.Tests.STensorBasic

open NumLean Tensor

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank} {s : Shape r}

example (x : STensor R s) (i : FinHTuple s) : R := x.get i

example (x : STensor R s) : STensor R s := STensor.ofFn fun i => x.get i

example (x y : STensor R s) (h : ∀ i, x.get i = y.get i) : x = y := STensor.ext h

example (x y : STensor R s) (h : ∀ i, x.get i = y.get i) : x = y := by ext i; exact h i

example (f : FinHTuple s → R) (i : FinHTuple s) : (STensor.ofFn f : STensor R s).get i = f i := by
  simp

example (x : STensor R s) : STensor.ofFn (fun i => x.get i) = x := by simp

end Generic

section Real

#synth STensorOps ℝ _

example : STensor ℝ h(3) = (FinHTuple h(3) → ℝ) := rfl

example : True := by
  fail_if_success
    have : STensor ℝ h(3) = (FinHTuple h(3) → ℝ) := by with_reducible rfl
  trivial

example (x : STensor ℝ h(3)) : STensor.ofFn x.get = x := rfl

example (f : FinHTuple h(2, 2) → ℝ) (i : FinHTuple h(2, 2)) :
    (STensor.ofFn f : STensor ℝ h(2, 2)).get i = f i := rfl

example (x : STensor ℝ h(3)) : (STensor.ofFn x.get : STensor ℝ h(3)).get (.ix1 ⟨1, by decide⟩) =
    x.get (.ix1 ⟨1, by decide⟩) := rfl

end Real

end NumLean.Tests.STensorBasic
