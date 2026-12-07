/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.Poly

/-!
# The value of a sum, a product and a maximum of polynomials

In the namespace `Bound.Lemmas.Poly`, for the polynomials of `Machine/Poly.lean`: the value (`Poly.eval`) of
`const` and `atom` (`eval_const`, `eval_atom`), of `add` is the sum (`eval_add`), of `mul` the product
(`eval_mul`), `cmax` is at least both (`le_eval_cmax_left`, `le_eval_cmax_right`), and `le` implies the order of
the values (`eval_le_of_le`). None of them needs the lists of terms to be sorted.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Bound

namespace Lemmas.Poly

open NumLean.KernelLang.Bound.Poly

variable (ν : Atom → Nat)

/-- The value of no terms. -/
theorem evalTerms_nil : evalTerms ν [] = 0 := rfl

/-- The value of a list of terms is the value of its first term plus the value of the rest. -/
theorem evalTerms_cons (t : Mono × Nat) (p : List (Mono × Nat)) :
    evalTerms ν (t :: p) = t.2 * mval ν t.1 + evalTerms ν p := by
  simp [evalTerms]

/-- The value of a merge with `+` is the sum of the values. -/
theorem evalTerms_merge_add (p q : List (Mono × Nat)) :
    evalTerms ν (merge (· + ·) p q) = evalTerms ν p + evalTerms ν q := by
  fun_induction merge (· + ·) p q with
  | case1 q => simp [evalTerms_nil]
  | case2 p _ => simp [evalTerms_nil]
  | case3 m c p c' q ih =>
    simp only [evalTerms_cons, ih]; rw [Nat.add_mul]; omega
  | case4 m c p m' c' q _ _ ih => simp only [evalTerms_cons, ih] at *; omega
  | case5 m c p m' c' q _ _ ih => simp only [evalTerms_cons, ih] at *; omega

/-- The value of a merge with `max` is at least the value of the first list. -/
theorem le_evalTerms_merge_max_left (p q : List (Mono × Nat)) :
    evalTerms ν p ≤ evalTerms ν (merge max p q) := by
  fun_induction merge max p q with
  | case1 q => simp [evalTerms_nil]
  | case2 p _ => exact Nat.le_refl _
  | case3 m c p c' q ih =>
    simp only [evalTerms_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) ih
  | case4 m c p m' c' q _ _ ih =>
    simp only [evalTerms_cons] at *; omega
  | case5 m c p m' c' q _ _ ih =>
    simp only [evalTerms_cons] at *; omega

/-- The value of a merge with `max` is at least the value of the second list. -/
theorem le_evalTerms_merge_max_right (p q : List (Mono × Nat)) :
    evalTerms ν q ≤ evalTerms ν (merge max p q) := by
  fun_induction merge max p q with
  | case1 q => exact Nat.le_refl _
  | case2 p _ => simp [evalTerms_nil]
  | case3 m c p c' q ih =>
    simp only [evalTerms_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) ih
  | case4 m c p m' c' q _ _ ih =>
    simp only [evalTerms_cons] at *; omega
  | case5 m c p m' c' q _ _ ih =>
    simp only [evalTerms_cons] at *; omega

/-- The value of a sum is the sum of the values. -/
theorem eval_add (p q : Poly) : (p.add q).eval ν = p.eval ν + q.eval ν :=
  evalTerms_merge_add ν _ _

/-- The coefficient-wise maximum is at least its first argument. -/
theorem le_eval_cmax_left (p q : Poly) : p.eval ν ≤ (p.cmax q).eval ν :=
  le_evalTerms_merge_max_left ν _ _

/-- The coefficient-wise maximum is at least its second argument. -/
theorem le_eval_cmax_right (p q : Poly) : q.eval ν ≤ (p.cmax q).eval ν :=
  le_evalTerms_merge_max_right ν _ _

/-- The value of a constant. -/
theorem eval_const (c : Nat) : (const c).eval ν = c := by
  unfold const eval
  by_cases h : c = 0
  · simp [h, evalTerms]
  · simp [h, evalTerms, mval]

/-- The value of an atom is its number. -/
theorem eval_atom (a : Atom) : (atom a).eval ν = ν a := by
  simp [atom, eval, evalTerms, mval]

/-- The value of a product of monomials. -/
theorem mval_mulMono (m m' : Mono) : mval ν (mulMono m m') = mval ν m * mval ν m' := by
  unfold mval mulMono
  rw [((List.mergeSort_perm (m ++ m') _).map ν).prod_nat, List.map_append, List.prod_append]

/-- The value of a list of terms times one term. -/
theorem evalTerms_scale (m : Mono) (c : Nat) (q : List (Mono × Nat)) :
    evalTerms ν (scale m c q) = c * mval ν m * evalTerms ν q := by
  unfold scale
  suffices h : ∀ (r : List (Mono × Nat)),
      evalTerms ν (q.foldl (fun r t => merge (· + ·) r [(mulMono m t.1, c * t.2)]) r)
        = evalTerms ν r + c * mval ν m * evalTerms ν q by
    simpa [evalTerms_nil] using h []
  induction q with
  | nil => intro r; simp [evalTerms_nil]
  | cons t q ih =>
    intro r
    rw [List.foldl_cons, ih, evalTerms_merge_add, evalTerms_cons, evalTerms_cons,
      evalTerms_nil, mval_mulMono]
    grind

/-- The value of a product is the product of the values. -/
theorem eval_mul (p q : Poly) : (p.mul q).eval ν = p.eval ν * q.eval ν := by
  unfold mul eval
  suffices h : ∀ (r : List (Mono × Nat)),
      evalTerms ν (p.terms.foldl (fun r t => merge (· + ·) r (scale t.1 t.2 q.terms)) r)
        = evalTerms ν r + evalTerms ν p.terms * evalTerms ν q.terms by
    simpa [evalTerms_nil] using h []
  generalize p.terms = pt
  induction pt with
  | nil => intro r; simp [evalTerms_nil]
  | cons t pt ih =>
    intro r
    rw [List.foldl_cons, ih, evalTerms_merge_add, evalTerms_scale, evalTerms_cons]
    grind

/-- `leTerms` implies the order of the values. -/
theorem evalTerms_le_of_leTerms (p q : List (Mono × Nat)) (h : leTerms p q = true) :
    evalTerms ν p ≤ evalTerms ν q := by
  fun_induction leTerms p q with
  | case1 q => simp [evalTerms_nil]
  | case2 => simp at h
  | case3 m c p c' q ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalTerms_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h.1) (ih h.2)
  | case4 m c p m' c' q _ _ ih =>
    have := ih h
    simp only [evalTerms_cons] at *; omega
  | case5 => simp at h

/-- `le` implies the order of the values. -/
theorem eval_le_of_le (p q : Poly) (h : p.le q = true) : p.eval ν ≤ q.eval ν :=
  evalTerms_le_of_leTerms ν _ _ h

end Lemmas.Poly

end Bound

end NumLean.KernelLang
