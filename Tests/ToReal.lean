module

public import NumLean

@[expose] public section

/-!
Tests for `ToReal`: the single map from a scalar to `ℝ` that the exact laws are stated through.

On `ℝ` both `toReal` and its inverse `ToReal.ofReal` are the literal identity function, so
`toReal x` and `ToReal.ofReal x` are `x` already at instance transparency and the bridged Mathlib
structures on `ℝ` (`rclikeOfRCOps ℝ`) are `ℝ`'s own. The floats take `ToReal.invFunOfZero`.
-/

namespace NumLean.Tests.ToReal

open NumLean

example (x : ℝ) : toReal x = x := by with_reducible_and_instances rfl

example : (inferInstance : ToReal ℝ) = instToRealReal := rfl

example (x : ℝ) : (ToReal.ofReal x : ℝ) = x := rfl

example (x : ℝ) : (ToReal.ofReal x : ℝ) = x := by with_reducible_and_instances rfl

example : rclikeOfRCOps ℝ = (inferInstance : RCLike ℝ) := by with_reducible_and_instances rfl

example (x : ℝ) : LawfulROps.requiv ℝ x = x := rfl

example (x : ℝ) : (LawfulROps.requiv ℝ).symm x = x := rfl

example : Function.Bijective (toReal : ℝ → ℝ) := LawfulROps.toReal_bijective (R := ℝ)

example (z : ℂ) : RCOps.toComplex (R := ℝ) z = z := rfl

example (z : ℂ) : (RCOps.ofComplex (R := ℝ) z : ℂ) = z := rfl

/-! ### `toRn` and `toCn`: the sums over the flat entries are norms -/

section ToRn

open Tensor

variable {X I Ks K : Type} {nX nI : ℕ} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [IndexType I nI] [HasDefaultFlatRepr K Ks]

example [ToReal K] (x : Tensor X I) :
    √(∑ k : Fin (nI * nX), toReal ((x.flat : Tensor K (Fin (nI * nX)))[k]) ^ 2) = ‖toRn x‖ := by
  simp

example [ToReal K] (x : Tensor X I) :
    ∑ k : Fin (nI * nX), toReal ((x.flat : Tensor K (Fin (nI * nX)))[k]) ^ 2 = ‖toRn x‖ ^ 2 := by
  simp

example {R : Type} [FieldOps R] [RCOps R K] [ToReal R] (x : Tensor X I) :
    √(∑ k : Fin (nI * nX), ‖RCOps.toComplex ((x.flat : Tensor K (Fin (nI * nX)))[k])‖ ^ 2) =
      ‖toCn x‖ := by
  simp

example [ToReal K] (x : Tensor X I) (k : Fin (nI * nX)) :
    toRn x k = toReal ((x.flat : Tensor K (Fin (nI * nX)))[k]) := by
  rw [toRn_apply, flatEquiv_apply']

/-- At a float tensor, with the sizes spelled as numerals. -/
example (x : Float^[3]) (k : Fin (3 * 1)) : toRn x k = toReal (x.flat[k]) := by
  rw [toRn_apply, flatEquiv_apply']

example (x : Float^[3]) (i : Fin 3) :
    toRealVec x i = toRn x (Fin.cast (Nat.mul_one 3).symm i) := toRealVec_eq_toRn x i

example (z : Complex64^[2, 2]) (i j : Fin 2) :
    z.toComplexMatrix i j = RCOps.toComplex (z[i, j]) := toComplexMatrix_apply z i j

example (x : Float^[3]) (i : Fin 3) : Tensor.equivFun x i = x[i] := rfl

example (f : Fin 3 → Float) : Tensor.equivFun.symm f = (Tensor.ofFn f : Float^[3]) := rfl

example : toRn (0 : Float^[3]) = 0 := toRn_zero

example (x : Float^[3]) (k : Fin (3 * 1)) : Tensor.flatEquiv x k = x.flat[k] := flatEquiv_apply' x k

example (w : EuclideanSpace ℝ (Fin (3 * 1))) : (Tensor.fromRn w : Float^[3]) =
    Tensor.flatEquiv.symm fun k => ToReal.ofReal (w k) := rfl

example (x : Float^[3]) (k : Fin (3 * 1)) : toCn x k = (toRn x k : ℂ) := toCn_apply_eq_toRn x k

end ToRn

end NumLean.Tests.ToReal
