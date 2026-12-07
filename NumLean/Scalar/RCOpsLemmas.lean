/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Bridge.Group
public import NumLean.Scalar.RCOps

/-!
# Lemmas on `LawfulRCOps`

Tier 2. The real and imaginary parts of a product, and `star` and `re` as additive homomorphisms
(`LawfulRCOps.starAddMonoidHom`, `LawfulRCOps.reAddMonoidHom`, which use the Mathlib structures of
`NumLean.Bridge`). The class is in `NumLean/Scalar/RCOps.lean`.
-/

@[expose] public section

namespace NumLean

namespace LawfulRCOps

variable {R : Type u} {K : Type v} [FieldOps R] [RCOps R K] [ToReal R] [LawfulRCOps K]

theorem mul_re (z w : K) : toReal (RCOps.re (z * w)) =
    toReal (RCOps.re z) * toReal (RCOps.re w) - toReal (RCOps.im z) * toReal (RCOps.im w) :=
  by simpa [RCOps.toComplex] using congrArg Complex.re (toComplex_mul z w)

theorem mul_im (z w : K) : toReal (RCOps.im (z * w)) =
    toReal (RCOps.re z) * toReal (RCOps.im w) + toReal (RCOps.im z) * toReal (RCOps.re w) :=
  by simpa [RCOps.toComplex] using congrArg Complex.im (toComplex_mul z w)

section BridgeStar

open scoped Bridge

/-- At exact scalars only: complex floats break it (`star 0 = make 0 (-0)`). -/
theorem star_zero : star (0 : K) = 0 := by
  have h := star_add (0 : K) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- `star` as an additive homomorphism, so `star` of a `Finset` sum is `map_sum`. -/
def starAddMonoidHom : K →+ K where
  toFun := star
  map_zero' := star_zero
  map_add' := star_add

@[simp] theorem starAddMonoidHom_apply (z : K) : starAddMonoidHom z = star z := rfl

/-- `z ↦ toReal (re z)` as an additive homomorphism, so it commutes with `Finset` sums by
`map_sum`. -/
def reAddMonoidHom : K →+ ℝ where
  toFun z := toReal (RCOps.re z)
  map_zero' := re_zero
  map_add' := re_add

@[simp] theorem reAddMonoidHom_apply (z : K) : reAddMonoidHom z = toReal (RCOps.re z) := rfl

end BridgeStar

end LawfulRCOps

namespace RCOps

section

variable {R : Type u} {K : Type v} [FieldOps R] [RCOps R K]

@[simp]
theorem toComplex_re [ToReal R] (z : K) : (toComplex z).re = toReal (re z) := rfl

@[simp]
theorem toComplex_im [ToReal R] (z : K) : (toComplex z).im = toReal (im z) := rfl

end

end RCOps

end NumLean
