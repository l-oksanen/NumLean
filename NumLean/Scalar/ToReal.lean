module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
public import NumLean.Meta.HierarchyGraph

/-!
# The real value of a scalar

Tier 1. `ToReal R` is the one noncomputable map `toReal : R → ℝ` from a real scalar to the real
number it represents. The law classes of `Algebra/` and `Scalar/` take it as a parameter.
-/

@[expose] public section

namespace NumLean

universe u

/-- `toReal x` is the exact real number that the value `x` represents (`0` for NaN and `±∞` on
floats), and `ofReal` is an inverse of it. They are noncomputable data, so they are not fields of
`ROps`. Law classes take `[ToReal R]` as a parameter, never as a parent (Mathlib's mixin pattern),
so that the exact laws and the rounding laws share one map and `ℝ` has a single `ToReal` path.

`ofReal` is a field so that it is the identity at `ℝ` by `rfl`. It is a right inverse where `toReal`
is surjective and a left inverse where `toReal` is injective (`toReal_ofReal`, `ofReal_toReal`); an
instance whose `toReal` is neither (the floats) takes `ToReal.invFunOfZero`. -/
@[hierarchy_graph algebra_lawful]
class ToReal (R : Type u) where
  toReal : R → ℝ
  ofReal : ℝ → R
  toReal_ofReal : Function.Surjective toReal → ∀ x : ℝ, toReal (ofReal x) = x
  ofReal_toReal : Function.Injective toReal → ∀ x : R, ofReal (toReal x) = x

export ToReal (toReal)

/-- The identity map, written as a literal function so that `toReal x` and `ofReal x` are `x` at
instance transparency. -/
instance instToRealReal : ToReal ℝ where
  toReal x := x
  ofReal x := x
  toReal_ofReal _ _ := rfl
  ofReal_toReal _ _ := rfl

/-- The `ToReal` of a map `toReal : R → ℝ` with `ofReal` its `Function.invFun` (an arbitrary
preimage if `toReal` is not surjective). `[Zero R]` provides the `Nonempty` instance that
`Function.invFun` needs. -/
@[instance_reducible]
noncomputable def ToReal.invFunOfZero {R : Type u} [Zero R] (toReal : R → ℝ) : ToReal R where
  toReal := toReal
  ofReal x := @Function.invFun R ℝ ⟨0⟩ toReal x
  toReal_ofReal h x := @Function.invFun_eq R ℝ ⟨0⟩ toReal x (h x)
  ofReal_toReal h x := @Function.leftInverse_invFun R ℝ ⟨0⟩ toReal h x

/-- The cast `ℚ → ℝ`, with `ofReal` an arbitrary preimage. -/
noncomputable instance instToRealRat : ToReal ℚ := ToReal.invFunOfZero fun q : ℚ => (q : ℝ)

@[simp] theorem toReal_rat (q : ℚ) : toReal q = (q : ℝ) := rfl

@[simp] theorem ToReal.ofReal_real (x : ℝ) : (ToReal.ofReal x : ℝ) = x := rfl

end NumLean
