module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
public import NumLean.Meta.HierarchyGraph

@[expose] public section

namespace NumLean

universe u

/-- `toReal x` is the exact real number that the value `x` represents (`0` for NaN and `±∞` on
floats). It is noncomputable data, so it is not a field of `ROps`. Law classes take `[ToReal R]` as
a parameter, never as a parent (Mathlib's mixin pattern), so that the exact laws and the rounding
laws share one map and `ℝ` has a single `ToReal` path. -/
@[hierarchy_graph algebra_lawful]
class ToReal (R : Type u) where
  toReal : R → ℝ

export ToReal (toReal)

/-- The identity map, written as a literal function so that `toReal x` is `x` at instance
transparency. -/
instance instToRealReal : ToReal ℝ := ⟨fun x => x⟩

example (x : ℝ) : toReal x = x := by with_reducible_and_instances rfl

/-- The inverse of `toReal` (an arbitrary preimage if `toReal` is not surjective). `[Zero R]`
provides the `Nonempty` instance that `Function.invFun` needs. -/
noncomputable def ToReal.ofReal {R : Type u} [ToReal R] [Zero R] (x : ℝ) : R :=
  @Function.invFun R ℝ ⟨0⟩ toReal x

theorem ToReal.toReal_ofReal {R : Type u} [ToReal R] [Zero R]
    (h : Function.Surjective (toReal : R → ℝ)) (x : ℝ) :
    toReal (ToReal.ofReal x : R) = x :=
  @Function.invFun_eq R ℝ ⟨0⟩ toReal x (h x)

theorem ToReal.ofReal_toReal {R : Type u} [ToReal R] [Zero R]
    (h : Function.Injective (toReal : R → ℝ)) (x : R) :
    ToReal.ofReal (toReal x) = x :=
  @Function.leftInverse_invFun R ℝ ⟨0⟩ toReal h x

@[simp] theorem ToReal.ofReal_real (x : ℝ) : (ToReal.ofReal x : ℝ) = x :=
  ToReal.toReal_ofReal (fun y => ⟨y, rfl⟩) x

end NumLean
