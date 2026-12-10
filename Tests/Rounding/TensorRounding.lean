/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Tensor
public import NumLean.Rounding.Instances

@[expose] public section

/-!
# Tests of the kernel bounds `LawfulRoundingTensorRingOps`

The instances at `Buffer Float`, `Buffer Float32` and `Array ℝ`, one `Float` bound per kernel with
the constants filled in (`tensorGemv`, `tensorDot`, the `Complex64` `tensorDot`, `rnormSq`, `rnorm`;
`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`), the identity-layout dot through its named
constants, and the exact `ℝ` case.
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
    (hfin : ROps.IsFinite ((TensorRingOps.tensorGemv (Ks := Buffer Float) (K := Float)
      false alpha (some beta) A amap x xmap y ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _)))
    (hn : (((cols.numel + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1)) :
    |toReal ((TensorRingOps.tensorGemv (Ks := Buffer Float) (K := Float)
          false alpha (some beta) A amap x xmap y ymap
          hymap)[(ymap i : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _)) -
        (toReal alpha *
            (∑ j : FinHTuple cols,
              toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _)) *
                toReal (x[(xmap j : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _))) +
          toReal beta * toReal (y[(ymap i : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (cols.numel + 2) *
          (|toReal alpha| *
              (∑ j : FinHTuple cols,
                |toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _)) *
                  toReal (x[(xmap j : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _))|) +
            |toReal beta * toReal (y[(ymap i : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _))|) +
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (cols.numel - 1)) *
            |toReal alpha| * cols.numel + 2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ) := by
  have := LawfulRoundingTensorRingOps.tensorGemv_error_le (Ks := Buffer Float) (R := Float)
    false alpha (some beta) A amap x xmap y ymap hymap i hfin (by rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow])
  rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this

/-- `tensorDot` on `Buffer Float` with the constants filled in. -/
theorem Float.tensorDot_err {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor Float (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor Float (Fin m)) (ymap : Layout shape h(m))
    (hfin : ROps.IsFinite (TensorRingOps.tensorDot (Ks := Buffer Float) (K := Float)
      xs xmap ys ymap))
    (hn : ((shape.numel : ℝ) * 2 ^ (-53 : ℤ) < 1)) :
    |toReal (TensorRingOps.tensorDot (Ks := Buffer Float) (K := Float) xs xmap ys ymap) -
        ∑ j : FinHTuple shape,
          toReal (xs[(xmap j)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _)) *
            toReal (ys[(ymap j)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _))| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) shape.numel *
          (∑ j : FinHTuple shape,
            |toReal (xs[(xmap j)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _)) *
              toReal (ys[(ymap j)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _))|) +
        (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (shape.numel - 1)) * shape.numel *
          2 ^ (-1075 : ℤ) := by
  have := LawfulRoundingTensorRingOps.tensorDot_error_le (Ks := Buffer Float) (R := Float)
    xs xmap ys ymap hfin (by rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow])
  rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this

/-- `tensorDot` on `Buffer Complex64` (the native kernel) with the constants filled in
(`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`): the sesquilinear dot product `∑ conj xᵢ yᵢ` errs by at most
`√2 γ_{N+1} ∑ ‖xᵢ‖‖yᵢ‖ + √2 (1 + γ_{N-1}) N (2 (1 + u) η)` in norm. -/
theorem Complex64.tensorDot_err {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor Complex64 (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor Complex64 (Fin m)) (ymap : Layout shape h(m))
    (hfin : RCOps.IsFinite (TensorRingOps.tensorDot (Ks := Buffer Complex64)
        (K := Complex64) xs xmap ys ymap))
    (hn : (((shape.numel + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1)) :
    ‖RCOps.toComplex (TensorRingOps.tensorDot (Ks := Buffer Complex64) (K := Complex64)
          xs xmap ys ymap) -
        ∑ j : FinHTuple shape,
          (starRingEnd ℂ) (RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _))) *
            RCOps.toComplex (ys[(ymap j : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _))‖ ≤
      Real.sqrt 2 * Rounding.gamma (2 ^ (-53 : ℤ)) (shape.numel + 1) *
          (∑ j : FinHTuple shape,
            ‖RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _))‖ *
              ‖RCOps.toComplex (ys[(ymap j : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _))‖) +
        Real.sqrt 2 * ((1 + Rounding.gamma (2 ^ (-53 : ℤ)) (shape.numel - 1)) * shape.numel *
          (2 * (1 + 2 ^ (-53 : ℤ)) * 2 ^ (-1075 : ℤ))) := by
  have := LawfulRoundingComplexTensorRingOps.tensorDot_error_le (Ks := Buffer Complex64)
    (K := Complex64) xs xmap ys ymap hfin (by rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow])
  simp only [cdotAbsErr, Rounding.loopUnderflow, Tensor.Lemmas.atLayout_def] at this
  rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this

/-- At `ℝ` the `tensorDot` at the identity layouts is the exact sum `∑ k, star xs[k] * ys[k]`
(`tensorDot_id_eq_sum`; the error bounds have `u = η = 0`). -/
example {n : Nat} (xs ys : Tensor ℝ (Fin n)) :
    TensorRingOps.tensorDot (Ks := Array ℝ) (K := ℝ) xs (Layout.id h(n)) ys (Layout.id h(n)) =
      ∑ k : Fin n, star xs[k] * ys[k] :=
  TensorRingOps.tensorDot_id_eq_sum xs ys

/-- `tensorDot` at the identity layouts of `Float` vectors, through its named constants
(`Rounding.loopUnderflow`): the sums are over `Fin n`. -/
example {n : Nat} (xs ys : Tensor Float (Fin n))
    (hfin : ROps.IsFinite (TensorRingOps.tensorDot (Ks := Buffer Float) (K := Float)
      xs (Layout.id h(n)) ys (Layout.id h(n))))
    (hn : Rounding.GammaValid (unitRoundoff Float) n) :=
  LawfulRoundingTensorRingOps.tensorDot_id_error_le (Ks := Buffer Float) (R := Float) xs ys hfin hn

/-- The fresh-output `tensorGemvNew` at `Buffer Float`: the entry `i` of the output (read at
`toFin i`) errs like `tensorGemv` at `beta = none`. -/
example {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc} (conjA : Bool)
    (alpha : Float) (A : Tensor Float (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Float (Fin xn)) (xmap : Layout cols h(xn)) (i : FinHTuple rows)
    (hfin : ROps.IsFinite
      ((TensorRingOps.tensorGemvNew (Ks := Buffer Float) conjA alpha A amap x xmap)[toFin i]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (cols.numel + 2)) :=
  LawfulRoundingTensorRingOps.tensorGemvNew_error_le (Ks := Buffer Float) (R := Float)
    conjA alpha A amap x xmap i hfin hn

/-- The fresh-output `tensorGemmNew` at `Buffer Float`, at the entry `(b, i, j)`. -/
example {an bn : Nat} {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj}
    {ks : Shape rk} (conjA conjB : Bool) (alpha : Float)
    (A : Tensor Float (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor Float (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js)
    (hfin : ROps.IsFinite ((TensorRingOps.tensorGemmNew (Ks := Buffer Float) conjA conjB alpha
      A amap B bmap)[toFin (b.prod (i.prod j))]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (ks.numel + 2)) :=
  LawfulRoundingTensorRingOps.tensorGemmNew_error_le (Ks := Buffer Float) (R := Float)
    conjA conjB alpha A amap B bmap b i j hfin hn

/-- The fresh-output `tensorGemvNew` at `Buffer Complex64`, in norm form without `β` terms. -/
example {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc} (conjA : Bool)
    (alpha : Complex64) (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn)) (i : FinHTuple rows)
    (hfin : RCOps.IsFinite
      ((TensorRingOps.tensorGemvNew (Ks := Buffer Complex64) conjA alpha A amap x xmap)[toFin i]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (cols.numel + 2)) :=
  LawfulRoundingComplexTensorRingOps.tensorGemvNew_error_le (Ks := Buffer Complex64)
    (K := Complex64) conjA alpha A amap x xmap i hfin hn

/-- The fresh-output `tensorGemmNew` at `Buffer Complex64`, at the entry `(b, i, j)`. -/
example {an bn : Nat} {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj}
    {ks : Shape rk} (conjA conjB : Bool) (alpha : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js)
    (hfin : RCOps.IsFinite ((TensorRingOps.tensorGemmNew (Ks := Buffer Complex64) conjA conjB
      alpha A amap B bmap)[toFin (b.prod (i.prod j))]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (ks.numel + 2)) :=
  LawfulRoundingComplexTensorRingOps.tensorGemmNew_error_le (Ks := Buffer Complex64)
    (K := Complex64) conjA conjB alpha A amap B bmap b i j hfin hn

/-- The `rnorm` of a `Float` tensor with the constants filled in (`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`):
`rnorm x = sqrt (re ⟪x, x⟫)` errs by at most `((1 + u)(1 + 2 γ_N) - 1) ‖x‖ + (1 + u) √D + η` with
`D = 2 * Rounding.loopUnderflow u η N`, `N = nI * nX` the number of scalar components. -/
theorem Float.rnorm_err {X : Type} {I : Type} {nX nI : Nat} [HasFlatRepr X (Buffer Float) nX]
    [IndexType I nI] [HasDefaultFlatRepr X (Buffer Float)] (x : Tensor X I)
    (hfin : ROps.IsFinite (RNorm.rnorm x : Float))
    (hn : (((nI * nX : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1)) :
    |toReal (RNorm.rnorm x : Float) - ‖toRn x‖| ≤
      ((1 + 2 ^ (-53 : ℤ)) * (1 + 2 * Rounding.gamma (2 ^ (-53 : ℤ)) (nI * nX)) - 1) * ‖toRn x‖ +
        (1 + 2 ^ (-53 : ℤ)) *
          Real.sqrt (2 * Rounding.loopUnderflow (2 ^ (-53 : ℤ)) (2 ^ (-1075 : ℤ)) (nI * nX)) +
        2 ^ (-1075 : ℤ) := by
  have := Tensor.Lemmas.rnorm_error_le (Ks := Buffer Float) (R := Float) x hfin
    (by rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow])
  simp only [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this
  exact this

/-- The `rnormSq` of a `Float` tensor with the constants filled in: `rnormSq x = re ⟪x, x⟫` errs
by at most `γ_N ‖x‖² + loopUnderflow u η N`. -/
theorem Float.rnormSq_err {X : Type} {I : Type} {nX nI : Nat} [HasFlatRepr X (Buffer Float) nX]
    [IndexType I nI] [HasDefaultFlatRepr X (Buffer Float)] (x : Tensor X I)
    (hfin : ROps.IsFinite (RNorm.rnormSq x : Float))
    (hn : (((nI * nX : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1)) :
    |toReal (RNorm.rnormSq x : Float) - ‖toRn x‖ ^ 2| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (nI * nX) * ‖toRn x‖ ^ 2 +
        Rounding.loopUnderflow (2 ^ (-53 : ℤ)) (2 ^ (-1075 : ℤ)) (nI * nX) := by
  have := Tensor.Lemmas.rnormSq_error_le (Ks := Buffer Float) (R := Float) x hfin
    (by rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow])
  simp only [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this
  exact this

end NumLean.Tests.TensorRounding
