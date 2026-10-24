module

public import NumLean.Data.STensor.Generate
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Unrolled sums over `Fin n`

`STensor.unrolledSum f` is `f 0 + f 1 + …` and `STensor.unrolledAltSum f` is
`f 0 - f 1 + f 2 - …`, sums over `Fin n` that are scalar-generic and need only `Add`, `Zero` (and
`Sub`): no `AddCommMonoid`, so they apply at `Float`. Both are generated once by `generate_unrolled_sums`
(`Generate.lean`).

Evaluation order: left-associated, `((f 0 + f 1) + f 2) + …` and `((f 0 - f 1) + f 2) - …`. For
`n ≤ 16`, the longest covered vector, the sum is unrolled, with `n - 1` operations and no `0 +`
(`f 0` for `n = 1`, `0` for `n = 0`); for larger `n` it is a `Fin.foldl` loop from `0`, adding the
terms of even index and subtracting the others in the alternating case.

The laws `unrolledSum_eq_sum` and `unrolledAltSum_eq_sum` state the value in `AddCommMonoid` and
`CommRing` (for the sign convention of `Matrix.det_succ_row_zero`); they cannot be applied at
`Float`, which has no such instance.

As with `STensor.ofFn`, a constant summand is unsupported at `n ≥ 2`: `unrolledSum fun _ => c`
applies the function under an `inline` marker, which the compiler rejects once the application
reduces to a parameter. Use `n • c` (or `STensor.const`) for those.
-/

@[expose] public section

namespace NumLean

namespace STensor

generate_unrolled_sums

variable {R : Type}

/-- The `Fin.foldl` loop of `unrolledSum` is the sum. -/
theorem foldl_add_eq_sum [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    Fin.foldl n (fun acc i => acc + f i) 0 = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]

/-- The loop of `unrolledAltSum`, with an accumulator. -/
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

/-! ### The unrolled alternatives

Each unrolled alternative for `n + 1 ≤ 16` is the alternative for `n` applied to
`fun i => f i.castSucc`, then one more term: a statement that holds by `rfl` at each of the 15 literal
`n`, so no `simp` normalises the 16-term bodies. The laws then follow by induction on `n ≤ 16` from
`Fin.sum_univ_castSucc`. -/

theorem unrolledSum_castSucc [Add R] [Zero R] {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 15)
    (f : Fin (n + 1) → R) :
    unrolledSum f = unrolledSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  interval_cases n <;> rfl

theorem unrolledAltSum_castSucc [Add R] [Sub R] [Zero R] {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 15)
    (f : Fin (n + 1) → R) :
    unrolledAltSum f =
      if n % 2 = 0 then unrolledAltSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)
      else unrolledAltSum (fun i : Fin n => f i.castSucc) - f (Fin.last n) := by
  interval_cases n <;> rfl

theorem unrolledSum_eq_sum_of_le [AddCommMonoid R] :
    ∀ (n : Nat), n ≤ 16 → ∀ f : Fin n → R, unrolledSum f = ∑ i, f i
  | 0, _, f => by simp [unrolledSum]
  | 1, _, f => (Fin.sum_univ_one f).symm
  | n + 2, h, f => by
    rw [unrolledSum_castSucc (by omega) (by omega) f, unrolledSum_eq_sum_of_le (n + 1) (by omega),
      Fin.sum_univ_castSucc f]

theorem unrolledAltSum_eq_sum_of_le [CommRing R] :
    ∀ (n : Nat), n ≤ 16 → ∀ f : Fin n → R, unrolledAltSum f = ∑ i : Fin n, (-1) ^ (i : ℕ) * f i
  | 0, _, f => by simp [unrolledAltSum]
  | 1, _, f => by simp [unrolledAltSum]
  | n + 2, h, f => by
    rw [unrolledAltSum_castSucc (by omega) (by omega) f,
      unrolledAltSum_eq_sum_of_le (n + 1) (by omega),
      Fin.sum_univ_castSucc fun i : Fin (n + 2) => (-1) ^ (i : ℕ) * f i]
    rcases Nat.even_or_odd (n + 1) with he | ho
    · simp [Nat.even_iff.mp he, he.neg_one_pow]
    · simp [Nat.odd_iff.mp ho, ho.neg_one_pow, sub_eq_add_neg]

@[simp] theorem unrolledSum_eq_sum [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    unrolledSum f = ∑ i, f i := by
  by_cases h : n ≤ 16
  · exact unrolledSum_eq_sum_of_le n h f
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    exact foldl_add_eq_sum _ _

@[simp] theorem unrolledAltSum_eq_sum [CommRing R] {n : Nat} (f : Fin n → R) :
    unrolledAltSum f = ∑ i : Fin n, (-1) ^ (i : ℕ) * f i := by
  by_cases h : n ≤ 16
  · exact unrolledAltSum_eq_sum_of_le n h f
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    exact foldl_alt_eq_sum _ _

end STensor

end NumLean
