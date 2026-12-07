/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# Simp lemmas for `↿`

`↿f` (`Function.HasUncurry.uncurry`) turns a curried function into a function of the tuple of its
arguments; it is what `⊞ G n => f G n` elaborates to. These lemmas let `simp` evaluate `↿f` on a
tuple: peel one argument off a pair, and drop `↿` on a one-argument function.
-/

namespace Function.HasUncurry

/-- `↿f` at `(a, c)` is `↿(f a)` at `c`. -/
@[simp] theorem uncurry_apply_pair {α β γ δ : Type _} [Function.HasUncurry β γ δ] (f : α → β)
    (a : α) (c : γ) : (↿f) (a, c) = (↿(f a)) c := rfl

/-- `↿f` of a one-argument function is `f`. -/
@[simp] theorem uncurry_apply_base {α β : Type _} (f : α → β) (a : α) : (↿f) a = f a := rfl

end Function.HasUncurry
