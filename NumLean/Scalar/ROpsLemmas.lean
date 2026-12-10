/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Bridge.Field
public import NumLean.Scalar.ROps

/-!
# Lemmas on `ROps` and `LawfulROps`

Tier 2. `toReal` as a bijection (`LawfulROps.requiv`) and a ring homomorphism
(`LawfulROps.toRealHom`, `LawfulROps.ofRealHom`, which use the Mathlib structures of
`NumLean.Bridge`), and the derived laws (`toReal_sub`, `toReal_div`, `min_eq_neg_max_neg`). The
classes are in `NumLean/Scalar/ROps.lean`.
-/

@[expose] public section

namespace NumLean

namespace ROps

section IsFinite

variable {R : Type u} [ROps R]

@[simp] theorem isFinite_eq_true_iff {x : R} :
    ROps.isFinite x = true ↔ IsFinite x :=
  Iff.rfl

end IsFinite

/-- The real part of a real scalar is itself (from `make_re_im` and `make_eq`). -/
theorem re_eq {R : Type u} [ROps R] (x : R) : RCOps.re x = x := by
  have h := RCOps.make_re_im (R := R) (K := R) x
  exact (ROps.make_eq _ _).symm.trans h

end ROps

namespace LawfulROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulROps R]

theorem toReal_injective : Function.Injective (toReal : R → ℝ) :=
  (LawfulROps.toReal_bijective (R := R)).1

theorem toReal_surjective : Function.Surjective (toReal : R → ℝ) :=
  (LawfulROps.toReal_bijective (R := R)).2

theorem toReal_ofReal (x : ℝ) : toReal (ToReal.ofReal x : R) = x :=
  ToReal.toReal_ofReal toReal_surjective x

theorem ofReal_toReal (x : R) : ToReal.ofReal (toReal x) = x :=
  ToReal.ofReal_toReal toReal_injective x

variable (R) in
/-- The identification of `R` with `ℝ` by `toReal`. -/
noncomputable def requiv : R ≃ ℝ where
  toFun := toReal
  invFun := ToReal.ofReal
  left_inv := ofReal_toReal
  right_inv := toReal_ofReal

omit [LawfulROps R] in
theorem re_eq (x : R) : toReal (RCOps.re x) = toReal x := by
  rw [show RCOps.re x = x from ROps.re_eq x]

theorem im_eq_zero (x : R) : toReal (RCOps.im x) = 0 := by
  rw [show RCOps.im x = 0 from ROps.im_eq_zero x, LawfulRCOps.toReal_zero (K := R)]

theorem toReal_sqrt (x : R) : toReal (ROps.sqrt x) = Real.sqrt (toReal x) := by
  rw [LawfulROps.sqrt_eq_ofReal, toReal_ofReal]

section BridgeHom

open scoped Bridge

/-- `toReal` is a ring homomorphism from `R`, with the field structure of `R` from its ops
(`Bridge`), to `ℝ`; so `toReal_one`, `toReal_sub`, `toReal_div` follow. -/
noncomputable def toRealHom : R →+* ℝ where
  toFun := toReal
  map_zero' := LawfulRCOps.toReal_zero (K := R)
  map_add' := LawfulRCOps.toReal_add (K := R)
  map_mul' := toReal_mul
  map_one' := by
    obtain ⟨x, hx⟩ := toReal_surjective (R := R) 1
    have h := toReal_mul x 1
    rw [mul_one, hx, one_mul] at h
    exact h.symm

theorem toRealHom_apply (x : R) : toRealHom x = toReal x := rfl

/-- `ToReal.ofReal` as a ring homomorphism `ℝ →+* R`, the inverse of `toRealHom`. -/
noncomputable def ofRealHom : ℝ →+* R where
  toFun := ToReal.ofReal
  map_one' := toReal_injective (by rw [toReal_ofReal]; exact (toRealHom (R := R)).map_one.symm)
  map_mul' x y := toReal_injective (by
    rw [toReal_mul, toReal_ofReal, toReal_ofReal, toReal_ofReal])
  map_zero' := toReal_injective (by rw [toReal_ofReal, LawfulRCOps.toReal_zero (K := R)])
  map_add' x y := toReal_injective (by
    rw [LawfulRCOps.toReal_add (K := R), toReal_ofReal, toReal_ofReal, toReal_ofReal])

theorem ofRealHom_apply (x : ℝ) : ofRealHom x = (ToReal.ofReal x : R) := rfl

theorem toReal_one_eq : toReal (1 : R) = 1 := (toRealHom (R := R)).map_one

theorem toReal_sub (x y : R) : toReal (x - y) = toReal x - toReal y :=
  map_sub (toRealHom (R := R)) x y

theorem toReal_div (x y : R) : toReal (x / y) = toReal x / toReal y :=
  map_div₀ (toRealHom (R := R)) x y

theorem toReal_pow (x : R) (n : Nat) : toReal (x ^ n) = toReal x ^ n :=
  map_pow (toRealHom (R := R)) x n

end BridgeHom

/-- In the exact model, `ROps.min a b = -ROps.max (-a) (-b)`. -/
theorem min_eq_neg_max_neg (a b : R) : ROps.min a b = -ROps.max (-a) (-b) := by
  apply toReal_injective
  rw [LawfulRCOps.toReal_neg (K := R), toReal_max, LawfulRCOps.toReal_neg (K := R),
    LawfulRCOps.toReal_neg (K := R), toReal_min, max_neg_neg, neg_neg]

end LawfulROps

end NumLean
