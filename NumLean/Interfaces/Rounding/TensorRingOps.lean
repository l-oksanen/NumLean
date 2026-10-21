module

public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Interfaces.Rounding.ROps
public import NumLean.Mathlib.Rounding.Gamma

@[expose] public section

/-!
# Kernel bounds for `TensorRingOps` on real scalars

`LawfulRoundingTensorRingOps Ks R` states, for the `TensorRingOps Ks R` kernels over a real scalar
`R` (`ROps R`, read through `toReal`), componentwise bounds of the computed result against the exact
real result, as in the prototype `LeanRounding/BLAS.lean`.

Notation in the statements: `u := unitRoundoff R`, `η := underflowBound R`, `γ k := Rounding.gamma u k`,
finiteness `ROps.isFinite v = true`. Every field assumes the **computed value is finite** (and, where
`γ k` appears, that `k * u < 1`). Exact sums are written as in
`TensorRingOps.tensorSum_eq_sum'` and `get_tensorGemv'`: `∑ j : Fin s.numel, let j := fromFin j; …`.
Entries of tensor outputs are addressed by index tuples: for `i : FinHTuple shape` the entry of
`tensorAxpy a xs xmap ys ymap _` is at `(ymap i : Nat)`, and for the matrix kernels at
`(amap (i.prod j) : Nat)` / `(cmap (i.prod j) : Nat)`. Entries outside the layout are not stated.

The laws hold for **every IEEE evaluation** of the kernels: a binary summation tree with `N` leaves
has depth at most `N - 1`, so the bounds with `γ (N - 1)` hold for every summation order (rule 5 of
the plan), with and without FMA, provided the C kernels are compiled with `-ffp-contract=off`.
At `ℝ` the instance is exact (`u = η = 0`).

The sesquilinear `tensorDot` is stated without `star`: on real scalars `star` is the identity (the
generic proofs take `hstar : ∀ a : R, star a = a`, discharged per instance). Complex scalars are
covered by `LawfulRoundingComplexTensorRingOps`, in norm form, since a complex product is not one
rounding.
-/

namespace NumLean

open Tensor Interfaces Algebra IndexType

/-- Componentwise error bounds of the `TensorRingOps` kernels over a real scalar `R`, against the
exact real results; see the module docstring. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingTensorRingOps (Ks : Type) (R : Type) [ROps R] [ToReal R]
    [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [TensorRingOps Ks R] : Prop where

  /-- `|fl(Σ xᵢ) - Σ xᵢ| ≤ γ(N-1) Σ |xᵢ|`. -/
  tensorSum_error_le {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n)) :
    ROps.isFinite (TensorRingOps.tensorSum (Ks := Ks) (K := R) xs xmap) = true →
    (((shape.numel - 1 : ℕ) : ℝ) * unitRoundoff R < 1) →
    |toReal (TensorRingOps.tensorSum (Ks := Ks) (K := R) xs xmap) -
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| ≤
      Rounding.gamma (unitRoundoff R) (shape.numel - 1) *
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          |toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|

  /-- `|fl(Σ xᵢ yᵢ) - Σ xᵢ yᵢ| ≤ γ N Σ |xᵢ yᵢ| + (1 + γ(N-1)) N η`. -/
  tensorDot_error_le {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor R (Fin m)) (ymap : Layout shape h(m)) :
    ROps.isFinite (TensorRingOps.tensorDot (Ks := Ks) (K := R) xs xmap ys ymap) = true →
    ((shape.numel : ℝ) * unitRoundoff R < 1) →
    |toReal (TensorRingOps.tensorDot (Ks := Ks) (K := R) xs xmap ys ymap) -
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) * toReal (ys[(ymap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| ≤
      Rounding.gamma (unitRoundoff R) shape.numel *
          (∑ j : Fin shape.numel,
            let j := fromFin (I := FinHTuple shape) j
            |toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
              toReal (ys[(ymap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        (1 + Rounding.gamma (unitRoundoff R) (shape.numel - 1)) * shape.numel *
          underflowBound R

  /-- `|fl(a xᵢ) - a xᵢ| ≤ u |a xᵢ| + η` at the scaled entries. -/
  tensorScal_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : R)
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (i : FinHTuple shape) :
    ROps.isFinite ((TensorRingOps.tensorScal (Ks := Ks) (K := R) a xs xmap hxmap)[(xmap i : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)) = true →
    |toReal ((TensorRingOps.tensorScal (Ks := Ks) (K := R) a xs xmap hxmap)[(xmap i : Nat)]'
          (FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        toReal a * toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| ≤
      unitRoundoff R * |toReal a * toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| +
        underflowBound R

  /-- `|fl(yᵢ xᵢ) - yᵢ xᵢ| ≤ u |yᵢ xᵢ| + η` at the destination entries. -/
  tensorMul_error_le {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor R (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    ROps.isFinite ((TensorRingOps.tensorMul (Ks := Ks) (K := R) xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true →
    |toReal ((TensorRingOps.tensorMul (Ks := Ks) (K := R) xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        toReal (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
          toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| ≤
      unitRoundoff R * |toReal (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
          toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| +
        underflowBound R

  /-- `|fl(yᵢ + a xᵢ) - (yᵢ + a xᵢ)| ≤ γ 2 (|a xᵢ| + |yᵢ|) + (1 + u) η`. -/
  tensorAxpy_error_le {r : Rank} {m n : Nat} {shape : Shape r} (a : R)
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor R (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    ROps.isFinite ((TensorRingOps.tensorAxpy (Ks := Ks) (K := R) a xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true →
    (2 * unitRoundoff R < 1) →
    |toReal ((TensorRingOps.tensorAxpy (Ks := Ks) (K := R) a xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
          toReal a * toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) 2 *
          (|toReal a * toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| +
            |toReal (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        (1 + unitRoundoff R) * underflowBound R

  /-- The same as `tensorAxpy_error_le`, with `x` read at `srcMap i` and `y` at `dstMap i` of the
  same tensor. -/
  tensorAxpySelf_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : R)
    (data : Tensor R (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (i : FinHTuple shape) :
    ROps.isFinite ((TensorRingOps.tensorAxpySelf (Ks := Ks) (K := R) a data srcMap dstMap hdst
      h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true →
    (2 * unitRoundoff R < 1) →
    |toReal ((TensorRingOps.tensorAxpySelf (Ks := Ks) (K := R) a data srcMap dstMap hdst
      h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
          toReal a * toReal (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) 2 *
          (|toReal a * toReal (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| +
            |toReal (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        (1 + unitRoundoff R) * underflowBound R

  /-- `|fl(Aᵢⱼ + α xᵢ yⱼ) - (Aᵢⱼ + α xᵢ yⱼ)| ≤ γ 3 (|α xᵢ yⱼ| + |Aᵢⱼ|) + (1 + u)((1 + u)|yⱼ| + 1) η`. -/
  tensorGer_error_le {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : R)
    (x : Tensor R (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor R (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor R (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) (i : FinHTuple rows) (j : FinHTuple cols) :
    ROps.isFinite ((TensorRingOps.tensorGer (Ks := Ks) (K := R) alpha x xmap y ymap A amap
      hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true →
    (3 * unitRoundoff R < 1) →
    |toReal ((TensorRingOps.tensorGer (Ks := Ks) (K := R) alpha x xmap y ymap A amap
      hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
          toReal alpha * toReal (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
            toReal (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) 3 *
          (|toReal alpha * toReal (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
              toReal (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| +
            |toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        (1 + unitRoundoff R) *
          ((1 + unitRoundoff R) * |toReal (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| + 1) *
          underflowBound R

  /-- `|fl(α Σⱼ Aᵢⱼ xⱼ + β yᵢ) - (α Σⱼ Aᵢⱼ xⱼ + β yᵢ)|
  ≤ γ(N+2) (|α| Σⱼ |Aᵢⱼ xⱼ| + |β yᵢ|) + ((1+u)² (1+γ(N-1)) |α| N + 2 (1+u)) η`, `N = cols.numel`. -/
  tensorGemv_error_le {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor R (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (i : FinHTuple rows) :
    ROps.isFinite ((TensorRingOps.tensorGemv (Ks := Ks) (K := R) alpha beta A amap x xmap y ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true →
    (((cols.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1) →
    |toReal ((TensorRingOps.tensorGemv (Ks := Ks) (K := R) alpha beta A amap x xmap y ymap
          hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal alpha *
            (∑ j : Fin cols.numel,
              let j := fromFin (I := FinHTuple cols) j
              toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                toReal (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) +
          toReal beta * toReal (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) (cols.numel + 2) *
          (|toReal alpha| *
              (∑ j : Fin cols.numel,
                let j := fromFin (I := FinHTuple cols) j
                |toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                  toReal (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
            |toReal beta * toReal (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        ((1 + unitRoundoff R) ^ 2 * (1 + Rounding.gamma (unitRoundoff R) (cols.numel - 1)) *
            |toReal alpha| * cols.numel + 2 * (1 + unitRoundoff R)) * underflowBound R

  /-- The `tensorGemv_error_le` bound entrywise for `C ← α A B + β C`, with `N = ks.numel`. -/
  tensorGemm_error_le {an bn cn : Nat} {ri rj rk : Rank} {is : Shape ri} {js : Shape rj}
    {ks : Shape rk}
    (alpha beta : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor R (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (i : FinHTuple is) (j : FinHTuple js) :
    ROps.isFinite ((TensorRingOps.tensorGemm (Ks := Ks) (K := R) alpha beta A amap B bmap C cmap
      hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true →
    (((ks.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1) →
    |toReal ((TensorRingOps.tensorGemm (Ks := Ks) (K := R) alpha beta A amap B bmap C cmap
          hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal alpha *
            (∑ k : Fin ks.numel,
              let k := fromFin (I := FinHTuple ks) k
              toReal (A[(amap (i.prod k) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                toReal (B[(bmap (k.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) +
          toReal beta * toReal (C[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) (ks.numel + 2) *
          (|toReal alpha| *
              (∑ k : Fin ks.numel,
                let k := fromFin (I := FinHTuple ks) k
                |toReal (A[(amap (i.prod k) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                  toReal (B[(bmap (k.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
            |toReal beta * toReal (C[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        ((1 + unitRoundoff R) ^ 2 * (1 + Rounding.gamma (unitRoundoff R) (ks.numel - 1)) *
            |toReal alpha| * ks.numel + 2 * (1 + unitRoundoff R)) * underflowBound R

end NumLean
