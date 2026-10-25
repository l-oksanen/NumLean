module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
@[expose] public section

/-!
# `List.foldl` with a guarded or a multiplicative step

Lemmas about `List.foldl` that the `Fold` files of `NumLean.Interfaces.Fold` use for their
statements about entry lists:

* `List.foldl_mul_eq_mul_prod` (`List.foldl_add_eq_add_sum` by `to_additive`): a fold that
  multiplies (adds) a function of each entry is `init` times the product (plus the sum) of the
  mapped list.
* `List.foldl_guarded_eq_filterMap`: a fold whose step is skipped when a guard fails is the fold
  over the `filterMap` of the entries that pass it.
-/

universe u v w

namespace List

@[to_additive]
theorem foldl_mul_eq_mul_prod {α : Type u} {A : Type v} [CommMonoid A]
    (xs : List α) (f : α → A) (init : A) :
    xs.foldl (fun acc x => acc * f x) init = init * (xs.map f).prod := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, mul_assoc]

/-- A fold with the guarded step `g (k a h) acc` for the entries `a` with `h : p a` (and `acc`
for the others) is the fold of `g` over the `filterMap` of the guarded values `k a h`. -/
theorem foldl_guarded_eq_filterMap {α : Type u} {β : Type v} {γ : Type w}
    (xs : List α) (init : β) (p : α → Prop) [DecidablePred p]
    (k : (a : α) → p a → γ) (g : γ → β → β) :
    xs.foldl (fun acc a => if h : p a then g (k a h) acc else acc) init =
      (xs.filterMap fun a => if h : p a then some (k a h) else none).foldl
        (fun acc b => g b acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : p x
      · simp [hx, ih]
      · simp [hx, ih]

end List
