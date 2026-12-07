/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.Generate
public import NumLean.Mathlib.Data.Fin.Foldl

/-!
# Unrolled sums over `Fin n`

`SmallTensor.unrolledSum f` is `f 0 + f 1 + …` and `SmallTensor.unrolledAltSum f` is
`f 0 - f 1 + f 2 - …`, sums over `Fin n` that are scalar-generic and need only `Add`, `Zero` (and
`Sub`): no `AddCommMonoid`, so they apply at `Float64`. Both are generated once by `generate_unrolled_sums`
(`Generate.lean`).

Evaluation order: left-associated, `((f 0 + f 1) + f 2) + …` and `((f 0 - f 1) + f 2) - …`. For
`n ≤ 16`, the longest covered vector, the sum is unrolled, with `n - 1` operations and no `0 +`
(`f 0` for `n = 1`, `0` for `n = 0`); for larger `n` it is a `Fin.foldl` loop from `0`, adding the
terms of even index and subtracting the others in the alternating case.

The laws `unrolledSum_eq_sum` and `unrolledAltSum_eq_sum` state the value in `AddCommMonoid` and
`CommRing` (for the sign convention of `Matrix.det_succ_row_zero`); they cannot be applied at
`Float64`, which has no such instance.

As with `SmallTensor.ofFn`, a constant summand is unsupported at `n ≥ 2`: `unrolledSum fun _ => c`
applies the function under an `inline` marker, which the compiler rejects once the application
reduces to a parameter. Use `n • c` (or `SmallTensor.const`) for those.

It serves `LinAlg.lean` and `Det.lean`, which sum with it.
-/

@[expose] public section

namespace NumLean

namespace SmallTensor


generate_unrolled_sums

variable {R : Type}

/-! ### The unrolled alternatives

Each unrolled alternative for `n + 1 ≤ 16` is the alternative for `n` applied to
`fun i => f i.castSucc`, then one more term: a statement that holds by `rfl` at each of the 15 literal
`n`, so no `simp` normalises the 16-term bodies. The laws then follow by induction on `n ≤ 16` from
`Fin.sum_univ_castSucc`. -/

theorem Lemmas.unrolledSum_castSucc [Add R] [Zero R] {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 15)
    (f : Fin (n + 1) → R) :
    unrolledSum f = unrolledSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  interval_cases n <;> rfl

open NumLean.SmallTensor.Lemmas

theorem Lemmas.unrolledAltSum_castSucc [Add R] [Sub R] [Zero R] {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 15)
    (f : Fin (n + 1) → R) :
    unrolledAltSum f =
      if n % 2 = 0 then unrolledAltSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)
      else unrolledAltSum (fun i : Fin n => f i.castSucc) - f (Fin.last n) := by
  interval_cases n <;> rfl

theorem Lemmas.unrolledSum_eq_sum_of_le [AddCommMonoid R] :
    ∀ (n : Nat), n ≤ 16 → ∀ f : Fin n → R, unrolledSum f = ∑ i, f i
  | 0, _, f => by simp [unrolledSum]
  | 1, _, f => (Fin.sum_univ_one f).symm
  | n + 2, h, f => by
    rw [unrolledSum_castSucc (by omega) (by omega) f, unrolledSum_eq_sum_of_le (n + 1) (by omega),
      Fin.sum_univ_castSucc f]

/-- The helper of `unrolledSum_eq_foldl`: the unrolled alternatives have no `0 +`, so the law needs `0` to
be a left unit. -/
private theorem Lemmas.unrolledSum_eq_foldl_of_le [Add R] [Zero R] (hzero : ∀ x : R, 0 + x = x) :
    ∀ (n : Nat), n ≤ 16 → ∀ f : Fin n → R, unrolledSum f = Fin.foldl n (fun acc i => acc + f i) 0
  | 0, _, _ => rfl
  | 1, _, f => by rw [Fin.foldl_succ, Fin.foldl_zero, hzero]; rfl
  | n + 2, h, f => by
    rw [unrolledSum_castSucc (by omega) (by omega) f, unrolledSum_eq_foldl_of_le hzero (n + 1) (by omega)]
    conv_rhs => rw [Fin.foldl_succ_last]

/-- `unrolledSum f` is the left fold of the terms from `0` when `0` is a left unit: the unrolled
alternatives have no `0 +`, and the loop above `16` starts at `0`. `unrolledSum_eq_sum` states the value
only in an `AddCommMonoid`; this is the law with no other assumption, for the scalars that have no such
instance and for the composition of writes (`BlockWrites.run_unrolledSum`). -/
theorem Lemmas.unrolledSum_eq_foldl [Add R] [Zero R] (hzero : ∀ x : R, 0 + x = x) {n : Nat} (f : Fin n → R) :
    unrolledSum f = Fin.foldl n (fun acc i => acc + f i) 0 := by
  by_cases h : n ≤ 16
  · exact unrolledSum_eq_foldl_of_le hzero n h f
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    rfl

theorem Lemmas.unrolledAltSum_eq_sum_of_le [CommRing R] :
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

@[simp] theorem Lemmas.unrolledSum_eq_sum [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    unrolledSum f = ∑ i, f i := by
  by_cases h : n ≤ 16
  · exact unrolledSum_eq_sum_of_le n h f
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    exact Fin.foldl_add_eq_sum _ _

@[simp] theorem Lemmas.unrolledAltSum_eq_sum [CommRing R] {n : Nat} (f : Fin n → R) :
    unrolledAltSum f = ∑ i : Fin n, (-1) ^ (i : ℕ) * f i := by
  by_cases h : n ≤ 16
  · exact unrolledAltSum_eq_sum_of_le n h f
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    exact Fin.foldl_alt_eq_sum _ _

/-- The induction principle of `unrolledAltSum`: the value after the `k`-th term is the value after
the `(k - 1)`-st term plus (`k` even) or minus (`k` odd) the `k`-th term, and the first is `f 0`.

It holds in any `[Add R] [Sub R] [Zero R]`, with no law, because `unrolledAltSum_eq_sum` needs
`CommRing`, which `AdaptiveFloat` is not. The hypothesis `hzero` is needed because the unrolled
alternatives (`n + 1 ≤ 16`) have no `0 +`, while the loop (`n + 1 ≥ 17`) starts with `0 + f 0`. -/
theorem Lemmas.unrolledAltSum_induction [Add R] [Sub R] [Zero R] {motive : ℕ → R → Prop} {n : ℕ}
    (f : Fin (n + 1) → R) (hzero : (0 : R) + f 0 = f 0) (h0 : motive 0 (f 0))
    (hadd : ∀ (k : ℕ) (hk : k + 1 < n + 1) (x : R), motive k x → (k + 1) % 2 = 0 →
      motive (k + 1) (x + f ⟨k + 1, hk⟩))
    (hsub : ∀ (k : ℕ) (hk : k + 1 < n + 1) (x : R), motive k x → (k + 1) % 2 = 1 →
      motive (k + 1) (x - f ⟨k + 1, hk⟩)) :
    motive n (unrolledAltSum f) := by
  by_cases h : n + 1 ≤ 16
  · induction n with
    | zero => exact h0
    | succ n ih =>
      rw [unrolledAltSum_castSucc (by omega) (by omega) f]
      have := ih (fun i => f i.castSucc) hzero h0
        (fun k hk x hx he => hadd k (by omega) x hx he)
        (fun k hk x hx he => hsub k (by omega) x hx he) (by omega)
      split_ifs with hp
      · exact hadd n (by omega) _ this hp
      · exact hsub n (by omega) _ this (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    simp only [unrolledAltSum]
    have key : ∀ (j : ℕ) (hj : j < m + 17),
        motive j (Fin.foldl (j + 1)
          (fun acc (i : Fin (j + 1)) => if i.val % 2 == 0 then acc + f ⟨i.val, by omega⟩
            else acc - f ⟨i.val, by omega⟩) 0) := by
      intro j hj
      induction j with
      | zero =>
        simp only [Fin.foldl_succ_last, Fin.foldl_zero]
        simp only [Fin.val_last, Nat.zero_mod, beq_self_eq_true, ite_true]
        show motive 0 (0 + f 0)
        rw [hzero]; exact h0
      | succ j ih =>
        rw [Fin.foldl_succ_last]
        have := ih (by omega)
        simp only [Fin.val_castSucc, Fin.val_last] at *
        split_ifs with hp
        · exact hadd j (by omega) _ this (by simpa using hp)
        · exact hsub j (by omega) _ this (by simpa using hp)
    exact key (m + 16) (by omega)

/-! ### The alternating sum with every sign `+`

`addAsSub` is `+` used as the `Sub` of the Laplace recursion of `det`: `SmallTensor.perm` is `det`'s
recursion at this `Sub`, and its alternating sums are the plain sums (`Lemmas.unrolledAltSum_addAsSub`). -/

section AddAsSub

variable {R : Type} {n : Nat}

/-- `+` as the `Sub` of the Laplace recursion: every sign `+`. Never an instance. -/
@[instance_reducible, inline] def addAsSub [Add R] : Sub R := ⟨fun a b => a + b⟩

/-- The alternating sum with every sign `+` is the sum. -/
theorem Lemmas.unrolledAltSum_addAsSub [Add R] [Zero R] (f : Fin n → R) :
    @unrolledAltSum R _ addAsSub _ n f = unrolledSum f := by
  by_cases h : n ≤ 16
  · interval_cases n <;> rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    simp only [unrolledAltSum, unrolledSum]
    congr 1
    funext acc i
    split <;> rfl

end AddAsSub

end SmallTensor

end NumLean
