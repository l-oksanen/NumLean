module

public import Init.Data.Nat.Log2
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# `Nat.log2` of a mantissa

* `Nat.log2_bounds`: `2 ^ log₂ m ≤ m < 2 ^ (log₂ m + 1)`.
* `Nat.log2_mul_pow`: shifting by `k` bits adds `k` to `log₂`.
-/

namespace Nat

/-- `2^(log₂ m) ≤ m < 2^(log₂ m + 1)`. -/
theorem log2_bounds {m : ℕ} (hm : m ≠ 0) : 2 ^ m.log2 ≤ m ∧ m < 2 ^ (m.log2 + 1) :=
  (Nat.log2_eq_iff hm).mp rfl

theorem log2_mul_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) : (m * 2 ^ k).log2 = m.log2 + k := by
  have hl := log2_bounds hm
  rw [Nat.log2_eq_iff (by positivity)]
  constructor
  · rw [pow_add]; exact Nat.mul_le_mul_right _ hl.1
  · rw [show m.log2 + k + 1 = (m.log2 + 1) + k by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hl.2 (by positivity)

end Nat
