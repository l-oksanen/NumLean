/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
The elementwise orders of `HTuple` and `Vector` are preorders (`le_refl`, `le_trans`), while `<ₑ`
keeps meaning "every entry is strictly smaller": it resolves to the dedicated `LT` instance, not to
the `x ≤ y ∧ ¬ y ≤ x` of `Preorder`.
-/

namespace NumLean.Tests.ElementwiseOrderPreorder

open NumLean

#synth Preorder (ElementwiseOrder (HTuple ℕ (.prod .leaf .leaf)))
#synth Preorder (ElementwiseOrder (Vector ℕ 3))

example (x : ElementwiseOrder (HTuple ℕ (.prod .leaf .leaf))) : x ≤ x := le_refl x

example {x y z : ElementwiseOrder (HTuple ℕ (.prod .leaf .leaf))} (h : x ≤ y) (h' : y ≤ z) :
    x ≤ z := le_trans h h'

example (x y : HTuple ℕ (.prod .leaf .leaf)) :
    (x <ₑ y) = HTuple.elementwiseLT x y := rfl

example (x : ElementwiseOrder (Vector ℕ 3)) : x ≤ x := le_refl x

example {x y z : ElementwiseOrder (Vector ℕ 3)} (h : x ≤ y) (h' : y ≤ z) : x ≤ z := le_trans h h'

example (x y : Vector ℕ 3) : (x <ₑ y) = (∀ i : Fin 3, x[i] < y[i]) := rfl

/-- The orders on `Vector` itself (core's lexicographic `LT`/`LE`) are unaffected: the instances
above live on the `ElementwiseOrder` wrapper. -/
example : (inferInstance : LT (Vector ℕ 3)) = Vector.instLT := rfl

example : (inferInstance : LE (Vector ℕ 3)) = Vector.instLE := rfl

end NumLean.Tests.ElementwiseOrderPreorder
