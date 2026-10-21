module

public import NumLean.Data.Scalars.Complex32.TensorRounding
public import NumLean.Data.Scalars.Complex64.TensorRounding
public import NumLean.Data.Scalars.Float32.TensorRounding
public import NumLean.Data.Scalars.Float64.TensorRounding
public import NumLean.Data.Scalars.Real.TensorRounding
public import NumLean.Data.Tensor.Algebra.Rounding

@[expose] public section

/-!
# Tests of the kernel bounds `LawfulRoundingTensorRingOps`

The instances at `Buffer Float`, `Buffer Float32` and `Array ℝ`, the `Float` bounds of `tensorGemv`
and `tensorDot` with the constants filled in (`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`; prototype `Float.gemv_err`),
and the exact `ℝ` case.
-/

namespace NumLean.Tests.TensorRounding

open NumLean Tensor IndexType

example : LawfulRoundingTensorRingOps (Buffer Float) Float := inferInstance
example : LawfulRoundingTensorRingOps (Buffer Float32) Float32 := inferInstance
example : LawfulRoundingTensorRingOps (Array ℝ) ℝ := inferInstance
example : LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 := inferInstance
example : LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 := inferInstance
example : LawfulRoundingComplexTensorRingOps (Array ℂ) ℂ := inferInstance

/-- `tensorGemv` on `Buffer Float` with the constants filled in: for every entry `i` of the
result, if the computed entry is finite and `(n + 2) 2⁻⁵³ < 1`, then the entry is within
`γ_{n+2}(|α| Σ|Aᵢⱼ xⱼ| + |β yᵢ|) + ((1+u)²(1+γ_{n-1})|α| n + 2(1+u)) η` of the exact value. -/
theorem Float.tensorGemv_err {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : Float)
    (A : Tensor Float (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Float (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor Float (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (i : FinHTuple rows)
    (hfin : ROps.isFinite ((TensorRingOps.tensorGemv (Ks := Buffer Float) (K := Float)
      alpha beta A amap x xmap y ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true)
    (hn : (((cols.numel + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1)) :
    |toReal ((TensorRingOps.tensorGemv (Ks := Buffer Float) (K := Float)
          alpha beta A amap x xmap y ymap
          hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal alpha *
            (∑ j : Fin cols.numel,
              let j := fromFin (I := FinHTuple cols) j
              toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                toReal (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) +
          toReal beta * toReal (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (cols.numel + 2) *
          (|toReal alpha| *
              (∑ j : Fin cols.numel,
                let j := fromFin (I := FinHTuple cols) j
                |toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                  toReal (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
            |toReal beta * toReal (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (cols.numel - 1)) *
            |toReal alpha| * cols.numel + 2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ) := by
  have := LawfulRoundingTensorRingOps.tensorGemv_error_le (Ks := Buffer Float) (R := Float)
    alpha beta A amap x xmap y ymap hymap i hfin (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] at this

/-- `tensorDot` on `Buffer Float` with the constants filled in. -/
theorem Float.tensorDot_err {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor Float (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor Float (Fin m)) (ymap : Layout shape h(m))
    (hfin : ROps.isFinite (TensorRingOps.tensorDot (Ks := Buffer Float) (K := Float)
      xs xmap ys ymap) = true)
    (hn : ((shape.numel : ℝ) * 2 ^ (-53 : ℤ) < 1)) :
    |toReal (TensorRingOps.tensorDot (Ks := Buffer Float) (K := Float) xs xmap ys ymap) -
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
            toReal (ys[(ymap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) shape.numel *
          (∑ j : Fin shape.numel,
            let j := fromFin (I := FinHTuple shape) j
            |toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
              toReal (ys[(ymap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (shape.numel - 1)) * shape.numel *
          2 ^ (-1075 : ℤ) := by
  have := LawfulRoundingTensorRingOps.tensorDot_error_le (Ks := Buffer Float) (R := Float)
    xs xmap ys ymap hfin (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] at this

/-- At `ℝ` the `tensorDot` error is `0`: `u = η = 0`, so the bound is `0`. -/
theorem real_tensorDot_exact {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor ℝ (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor ℝ (Fin m)) (ymap : Layout shape h(m)) :
    toReal (TensorRingOps.tensorDot (Ks := Array ℝ) (K := ℝ) xs xmap ys ymap) =
      ∑ j : Fin shape.numel,
        let j := fromFin (I := FinHTuple shape) j
        toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
          toReal (ys[(ymap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) := by
  have h := LawfulRoundingTensorRingOps.tensorDot_error_le (Ks := Array ℝ) (R := ℝ)
    xs xmap ys ymap rfl (by rw [unitRoundoff_real]; simp)
  rw [unitRoundoff_real, underflowBound_real] at h
  have h0 : ∀ k, Rounding.gamma (0 : ℝ) k = 0 := fun k => by simp [Rounding.gamma]
  rw [h0, h0] at h
  simp only [zero_mul, mul_zero, add_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- `tensorDot` on `Buffer Complex64` (the native kernel) with the constants filled in
(`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`): the sesquilinear dot product `∑ conj xᵢ yᵢ` errs by at most
`√2 γ_{N+1} ∑ ‖xᵢ‖‖yᵢ‖ + √2 (1 + γ_{N-1}) N (2 (1 + u) η)` in norm. -/
theorem Complex64.tensorDot_err {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor Complex64 (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor Complex64 (Fin m)) (ymap : Layout shape h(m))
    (hfin : ROps.isFinite (RCOps.re (TensorRingOps.tensorDot (Ks := Buffer Complex64)
        (K := Complex64) xs xmap ys ymap)) = true ∧
      ROps.isFinite (RCOps.im (TensorRingOps.tensorDot (Ks := Buffer Complex64)
        (K := Complex64) xs xmap ys ymap)) = true)
    (hn : (((shape.numel + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1)) :
    ‖RCOps.toComplex (TensorRingOps.tensorDot (Ks := Buffer Complex64) (K := Complex64)
          xs xmap ys ymap) -
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          (starRingEnd ℂ) (RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) *
            RCOps.toComplex (ys[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
      Real.sqrt 2 * Rounding.gamma (2 ^ (-53 : ℤ)) (shape.numel + 1) *
          (∑ j : Fin shape.numel,
            let j := fromFin (I := FinHTuple shape) j
            ‖RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
              ‖RCOps.toComplex (ys[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖) +
        Real.sqrt 2 * ((1 + Rounding.gamma (2 ^ (-53 : ℤ)) (shape.numel - 1)) * shape.numel *
          (2 * (1 + 2 ^ (-53 : ℤ)) * 2 ^ (-1075 : ℤ))) := by
  have := LawfulRoundingComplexTensorRingOps.tensorDot_error_le (Ks := Buffer Complex64)
    (K := Complex64) xs xmap ys ymap hfin (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] at this

/-- At `ℂ` the `tensorDot` error is `0`: `u = η = 0`, so the bound is `0`. The statement is about
`ArrayType.tensorDot`, the body of the `TensorRingOps (Array ℂ) ℂ` kernel. -/
theorem complex_tensorDot_exact {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor ℂ (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor ℂ (Fin m)) (ymap : Layout shape h(m)) :
    RCOps.toComplex (ArrayType.tensorDot xs xmap ys ymap) =
      ∑ j : Fin shape.numel,
        let j := fromFin (I := FinHTuple shape) j
        (starRingEnd ℂ) (RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) *
          RCOps.toComplex (ys[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) := by
  have h := LawfulRoundingComplexTensorRingOps.tensorDot_error_le (Ks := Array ℂ) (K := ℂ)
    xs xmap ys ymap ⟨rfl, rfl⟩ (by rw [unitRoundoff_real]; simp)
  rw [unitRoundoff_real, underflowBound_real] at h
  have h0 : ∀ k, Rounding.gamma (0 : ℝ) k = 0 := fun k => by simp [Rounding.gamma]
  rw [h0, h0] at h
  simp only [zero_mul, mul_zero, add_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- The `rnorm` of a `Float` tensor with the constants filled in (`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`):
`rnorm x = sqrt (re ⟪x, x⟫)` errs by at most `(2 γ_N + u (1 + 2 γ_N)) ‖x‖ + (1 + u) √(2 (1 + γ_{N-1}) N η) + η`,
`N = nI * nX` the number of scalar components. -/
theorem Float.rnorm_err {X : Type} {I : Type} {nX nI : Nat} [HasFlatRepr X (Buffer Float) nX]
    [IndexType I nI] [HasDefaultFlatRepr X (Buffer Float)] (x : Tensor X I)
    (hfin : ROps.isFinite (RNorm.rnorm x : Float) = true)
    (hn : (((nI * nX : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1)) :
    |toReal (RNorm.rnorm x : Float) -
        Real.sqrt (∑ k : Fin (nI * nX),
          toReal ((x.flat : Tensor Float (Fin (nI * nX)))[k]) ^ 2)| ≤
      (2 * Rounding.gamma (2 ^ (-53 : ℤ)) (nI * nX) +
          2 ^ (-53 : ℤ) * (1 + 2 * Rounding.gamma (2 ^ (-53 : ℤ)) (nI * nX))) *
        Real.sqrt (∑ k : Fin (nI * nX),
          toReal ((x.flat : Tensor Float (Fin (nI * nX)))[k]) ^ 2) +
      (1 + 2 ^ (-53 : ℤ)) * Real.sqrt (2 * ((1 + Rounding.gamma (2 ^ (-53 : ℤ)) (nI * nX - 1)) *
        (nI * nX : ℕ) * 2 ^ (-1075 : ℤ))) + 2 ^ (-1075 : ℤ) := by
  have := Tensor.rnorm_error_le (Ks := Buffer Float) (R := Float) (fun _ => rfl) x hfin
    (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] at this

end NumLean.Tests.TensorRounding
