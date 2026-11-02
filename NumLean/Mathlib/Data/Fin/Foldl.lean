module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity

/-!
# `Fin.foldl` loops as sums

The value of an additive loop over `Fin n`, in `AddCommMonoid` and, for the alternating sum, in
`CommRing`. They do not apply at floats, which have no such instance.
-/

public section

namespace Fin

variable {R : Type*}

/-- A `Fin.foldl` loop that adds `f i` from `0` is the sum of the `f i`. -/
theorem foldl_add_eq_sum [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    Fin.foldl n (fun acc i => acc + f i) 0 = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]

/-- A `Fin.foldl` loop from `0` that adds the terms of even index and subtracts the others is the
alternating sum. -/
theorem foldl_alt_eq_sum [CommRing R] (n : Nat) (f : Fin n → R) :
    Fin.foldl n (fun acc i => if i.val % 2 == 0 then acc + f i else acc - f i) 0 =
      ∑ i : Fin n, (-1) ^ (i : ℕ) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at *
    rw [ih (fun i => f i.castSucc)]
    rcases Nat.even_or_odd n with h | h
    · simp [Nat.even_iff.mp h, h.neg_one_pow]
    · simp [Nat.odd_iff.mp h, h.neg_one_pow, sub_eq_add_neg]

end Fin
