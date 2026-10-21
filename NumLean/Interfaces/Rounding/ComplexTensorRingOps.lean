module

public import NumLean.Interfaces.Rounding.TensorRingOps
public import NumLean.Interfaces.Rounding.RCOps

@[expose] public section

/-!
# Kernel bounds for `TensorRingOps` on complex scalars (norm form)

`LawfulRoundingComplexTensorRingOps Ks K` states, for the `TensorRingOps Ks K` kernels over a complex
scalar `K` (`RCOps R K` over the real scalar `R`, read through `RCOps.toComplex`), bounds of the
**norm** of the error against the exact complex result. It is a separate class from
`LawfulRoundingTensorRingOps`: a complex product is not one rounding (its real and imaginary parts
are `a c - b d` and `a d + b c`, each with two roundings), so the real constants do not apply, and a
componentwise statement would fix an evaluation. The bounds hold for every IEEE evaluation, with or
without FMA, and for every summation order (a tree with `N` leaves has depth ≤ `N - 1`).

Notation: `z̃ := RCOps.toComplex z`; a value `v` is finite when `ROps.isFinite (RCOps.re v) = true`
and `ROps.isFinite (RCOps.im v) = true`; `u := unitRoundoff R`, `η := underflowBound R`,
`γ k := Rounding.gamma u k`, `μ := √2 * γ 2` (relative error of a complex product, from
`LawfulRoundingRCOps.re_mul_error_le`/`im_mul_error_le`) and `κ := √2 * (2 * (1 + u) * η)` (its
absolute error). A complex product errs by at most `μ ‖·‖ ‖·‖ + κ`, and a complex addition of
approximate operands by `(1 + u) E + u ‖exact‖`; the constants of the fields are what these two
rules give when composed along the kernels.

Every field assumes that the computed value is finite. Entries are tuple-indexed and sums are
`Fin numel` sums, as in `LawfulRoundingTensorRingOps`; `tensorDot` is sesquilinear
(`∑ conj xᵢ * yᵢ`).
-/

namespace NumLean

open Tensor Interfaces Algebra IndexType

/-- Norm-form error bounds of the `TensorRingOps` kernels over a complex scalar `K`; see the module
docstring. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingComplexTensorRingOps (Ks : Type) (K : Type) {R : outParam Type} [ROps R]
    [ToReal R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K] :
    Prop where

  /-- `‖fl(Σ xᵢ) - Σ xᵢ‖ ≤ γ(N-1) Σ ‖xᵢ‖`. -/
  tensorSum_error_le {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    (ROps.isFinite (RCOps.re (TensorRingOps.tensorSum (Ks := Ks) (K := K) xs xmap)) = true ∧
      ROps.isFinite (RCOps.im (TensorRingOps.tensorSum (Ks := Ks) (K := K) xs xmap)) = true) →
    (((shape.numel - 1 : ℕ) : ℝ) * unitRoundoff R < 1) →
    ‖RCOps.toComplex (TensorRingOps.tensorSum (Ks := Ks) (K := K) xs xmap) -
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
      Rounding.gamma (unitRoundoff R) (shape.numel - 1) *
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          ‖RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖

  /-- `‖fl(Σ conj xᵢ yᵢ) - Σ conj xᵢ yᵢ‖ ≤ √2 γ(N+1) Σ ‖xᵢ‖ ‖yᵢ‖ + √2 (1 + γ(N-1)) N (2 (1 + u) η)`
  (prototype `Cx.cdot_err`). -/
  tensorDot_error_le {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    (ROps.isFinite (RCOps.re (TensorRingOps.tensorDot (Ks := Ks) (K := K) xs xmap ys ymap)) = true ∧
      ROps.isFinite (RCOps.im (TensorRingOps.tensorDot (Ks := Ks) (K := K) xs xmap ys ymap)) =
        true) →
    (((shape.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1) →
    ‖RCOps.toComplex (TensorRingOps.tensorDot (Ks := Ks) (K := K) xs xmap ys ymap) -
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          (starRingEnd ℂ) (RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) *
            RCOps.toComplex (ys[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
      Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (shape.numel + 1) *
          (∑ j : Fin shape.numel,
            let j := fromFin (I := FinHTuple shape) j
            ‖RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
              ‖RCOps.toComplex (ys[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖) +
        Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (shape.numel - 1)) * shape.numel *
          (2 * (1 + unitRoundoff R) * underflowBound R))

  /-- `‖fl(a xᵢ) - a xᵢ‖ ≤ μ ‖a‖ ‖xᵢ‖ + κ`. -/
  tensorScal_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (i : FinHTuple shape) :
    (ROps.isFinite (RCOps.re ((TensorRingOps.tensorScal (Ks := Ks) (K := K) a xs xmap
        hxmap)[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
      ROps.isFinite (RCOps.im ((TensorRingOps.tensorScal (Ks := Ks) (K := K) a xs xmap
        hxmap)[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
    (2 * unitRoundoff R < 1) →
    ‖RCOps.toComplex ((TensorRingOps.tensorScal (Ks := Ks) (K := K) a xs xmap
        hxmap)[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        RCOps.toComplex a * RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
      Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2 * ‖RCOps.toComplex a‖ *
          ‖RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)

  /-- `‖fl(yᵢ xᵢ) - yᵢ xᵢ‖ ≤ μ ‖yᵢ‖ ‖xᵢ‖ + κ`. -/
  tensorMul_error_le {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    (ROps.isFinite (RCOps.re ((TensorRingOps.tensorMul (Ks := Ks) (K := K) xs xmap ys ymap
        hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
      ROps.isFinite (RCOps.im ((TensorRingOps.tensorMul (Ks := Ks) (K := K) xs xmap ys ymap
        hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
    (2 * unitRoundoff R < 1) →
    ‖RCOps.toComplex ((TensorRingOps.tensorMul (Ks := Ks) (K := K) xs xmap ys ymap
        hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
          RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
      Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2 *
          ‖RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
          ‖RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)

  /-- `‖fl(yᵢ + a xᵢ) - (yᵢ + a xᵢ)‖ ≤ ((1 + u)(1 + μ) - 1) ‖a‖ ‖xᵢ‖ + u ‖yᵢ‖ + (1 + u) κ`. -/
  tensorAxpy_error_le {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    (ROps.isFinite (RCOps.re ((TensorRingOps.tensorAxpy (Ks := Ks) (K := K) a xs xmap ys ymap
        hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
      ROps.isFinite (RCOps.im ((TensorRingOps.tensorAxpy (Ks := Ks) (K := K) a xs xmap ys ymap
        hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
    (2 * unitRoundoff R < 1) →
    ‖RCOps.toComplex ((TensorRingOps.tensorAxpy (Ks := Ks) (K := K) a xs xmap ys ymap
        hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
          RCOps.toComplex a * RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
      ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) - 1) *
          ‖RCOps.toComplex a‖ *
          ‖RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        unitRoundoff R * ‖RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        (1 + unitRoundoff R) * (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R))

  /-- The same as `tensorAxpy_error_le`, with `x` read at `srcMap i` and `y` at `dstMap i` of the
  same tensor. -/
  tensorAxpySelf_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (i : FinHTuple shape) :
    (ROps.isFinite (RCOps.re ((TensorRingOps.tensorAxpySelf (Ks := Ks) (K := K) a data srcMap dstMap
        hdst h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
      ROps.isFinite (RCOps.im ((TensorRingOps.tensorAxpySelf (Ks := Ks) (K := K) a data srcMap dstMap
        hdst h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
    (2 * unitRoundoff R < 1) →
    ‖RCOps.toComplex ((TensorRingOps.tensorAxpySelf (Ks := Ks) (K := K) a data srcMap dstMap hdst
          h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (RCOps.toComplex (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
          RCOps.toComplex a * RCOps.toComplex (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
      ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) - 1) *
          ‖RCOps.toComplex a‖ *
          ‖RCOps.toComplex (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        unitRoundoff R * ‖RCOps.toComplex (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        (1 + unitRoundoff R) * (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R))

  /-- `‖fl(Aᵢⱼ + α xᵢ yⱼ) - (Aᵢⱼ + α xᵢ yⱼ)‖
  ≤ ((1 + u)(1 + μ)² - 1) ‖α‖ ‖xᵢ‖ ‖yⱼ‖ + u ‖Aᵢⱼ‖ + (1 + u)((1 + μ) ‖yⱼ‖ + 1) κ`. -/
  tensorGer_error_le {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) (i : FinHTuple rows) (j : FinHTuple cols) :
    (ROps.isFinite (RCOps.re ((TensorRingOps.tensorGer (Ks := Ks) (K := K) alpha x xmap y ymap A amap
        hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
      ROps.isFinite (RCOps.im ((TensorRingOps.tensorGer (Ks := Ks) (K := K) alpha x xmap y ymap A amap
        hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
    (2 * unitRoundoff R < 1) →
    ‖RCOps.toComplex ((TensorRingOps.tensorGer (Ks := Ks) (K := K) alpha x xmap y ymap A amap
          hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
          RCOps.toComplex alpha * RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
            RCOps.toComplex (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
      ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) ^ 2 - 1) *
          ‖RCOps.toComplex alpha‖ *
          ‖RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
          ‖RCOps.toComplex (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        unitRoundoff R * ‖RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        (1 + unitRoundoff R) *
          ((1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) *
              ‖RCOps.toComplex (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ + 1) *
          (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R))

  /-- `‖fl(α Σⱼ Aᵢⱼ xⱼ + β yᵢ) - (α Σⱼ Aᵢⱼ xⱼ + β yᵢ)‖
  ≤ ((1+u)(1+μ)(1+√2 γ(N+1)) - 1) ‖α‖ Σⱼ ‖Aᵢⱼ‖ ‖xⱼ‖ + ((1+u)(1+μ) - 1) ‖β‖ ‖yᵢ‖
  + (1+u)((1+μ) ‖α‖ (√2 (1+γ(N-1)) N (2(1+u)η)) + 2κ)`, `N = cols.numel`. -/
  tensorGemv_error_le {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (i : FinHTuple rows) :
    (ROps.isFinite (RCOps.re ((TensorRingOps.tensorGemv (Ks := Ks) (K := K) alpha beta A amap x xmap
        y ymap hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
      ROps.isFinite (RCOps.im ((TensorRingOps.tensorGemv (Ks := Ks) (K := K) alpha beta A amap x xmap
        y ymap hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
    (((cols.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1) →
    ‖RCOps.toComplex ((TensorRingOps.tensorGemv (Ks := Ks) (K := K) alpha beta A amap x xmap y ymap
          hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (RCOps.toComplex alpha *
            (∑ j : Fin cols.numel,
              let j := fromFin (I := FinHTuple cols) j
              RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                RCOps.toComplex (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) +
          RCOps.toComplex beta * RCOps.toComplex (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
      ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) *
            (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (cols.numel + 1)) - 1) *
          ‖RCOps.toComplex alpha‖ *
          (∑ j : Fin cols.numel,
            let j := fromFin (I := FinHTuple cols) j
            ‖RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
              ‖RCOps.toComplex (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖) +
        ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) - 1) *
          ‖RCOps.toComplex beta‖ *
          ‖RCOps.toComplex (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        (1 + unitRoundoff R) *
          ((1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) * ‖RCOps.toComplex alpha‖ *
              (Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (cols.numel - 1)) * cols.numel *
                (2 * (1 + unitRoundoff R) * underflowBound R))) +
            2 * (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)))

  /-- The `tensorGemv_error_le` bound entrywise for `C ← α A B + β C`, with `N = ks.numel`. -/
  tensorGemm_error_le {an bn cn : Nat} {ri rj rk : Rank} {is : Shape ri} {js : Shape rj}
    {ks : Shape rk}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (i : FinHTuple is) (j : FinHTuple js) :
    (ROps.isFinite (RCOps.re ((TensorRingOps.tensorGemm (Ks := Ks) (K := K) alpha beta A amap B bmap
        C cmap hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
      ROps.isFinite (RCOps.im ((TensorRingOps.tensorGemm (Ks := Ks) (K := K) alpha beta A amap B bmap
        C cmap hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
    (((ks.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1) →
    ‖RCOps.toComplex ((TensorRingOps.tensorGemm (Ks := Ks) (K := K) alpha beta A amap B bmap C cmap
          hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (RCOps.toComplex alpha *
            (∑ k : Fin ks.numel,
              let k := fromFin (I := FinHTuple ks) k
              RCOps.toComplex (A[(amap (i.prod k) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                RCOps.toComplex (B[(bmap (k.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) +
          RCOps.toComplex beta * RCOps.toComplex (C[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
      ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) *
            (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (ks.numel + 1)) - 1) *
          ‖RCOps.toComplex alpha‖ *
          (∑ k : Fin ks.numel,
            let k := fromFin (I := FinHTuple ks) k
            ‖RCOps.toComplex (A[(amap (i.prod k) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
              ‖RCOps.toComplex (B[(bmap (k.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖) +
        ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) - 1) *
          ‖RCOps.toComplex beta‖ *
          ‖RCOps.toComplex (C[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
        (1 + unitRoundoff R) *
          ((1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) * ‖RCOps.toComplex alpha‖ *
              (Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (ks.numel - 1)) * ks.numel *
                (2 * (1 + unitRoundoff R) * underflowBound R))) +
            2 * (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)))

end NumLean
