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

Each field names its constants with `let`: `N` the number of summed terms, `u := unitRoundoff R`,
`γ := Rounding.gamma u`, `μ := cmulRelErr R = √2 γ 2` (relative error of a complex product) and
`κ := cmulAbsErr R = √2 (2 (1 + u) η)` (its absolute error); a loop of `N` products adds
`cdotAbsErr R N`. Primed names are the complex values the operands represent: `x' j` is
`RCOps.toComplex (xs.atLayout xmap j)`. A complex product errs by at most `μ ‖·‖ ‖·‖ + κ`, and a
complex addition of approximate operands by `(1 + u) E + u ‖exact‖`; the constants of the fields
are what these two rules give when composed along the kernels.

Every field assumes that the computed value is finite (`RCOps.IsFinite`). Operands are read
through their layouts (`Tensor.atLayout`) and sums are `Fin N` sums through `fromFin`, as in
`LawfulRoundingTensorRingOps`; `tensorDot` is sesquilinear (`∑ conj xⱼ * yⱼ`).
-/

namespace NumLean

open Tensor Interfaces Algebra IndexType

/-- Norm-form error bounds of the `TensorRingOps` kernels over a complex scalar `K`; see the module
docstring. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingComplexTensorRingOps (Ks : Type) (K : Type) {R : outParam Type} [ROps R]
    [ToReal R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K] :
    Prop where

  /-- `‖fl(Σ xⱼ) - Σ xⱼ‖ ≤ γ(N-1) Σ ‖xⱼ‖`. -/
  tensorSum_error_le {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorSum (Ks := Ks) xs xmap
    let x' := fun j : FinHTuple shape => RCOps.toComplex (xs.atLayout xmap j)
    RCOps.IsFinite s → Rounding.GammaValid u (N - 1) →
    ‖RCOps.toComplex s - ∑ j : Fin N, x' (fromFin j)‖ ≤ γ (N - 1) * ∑ j : Fin N, ‖x' (fromFin j)‖

  /-- `‖fl(Σ conj xⱼ yⱼ) - Σ conj xⱼ yⱼ‖ ≤ √2 γ(N+1) Σ ‖xⱼ‖ ‖yⱼ‖ + cdotAbsErr R N`
  (prototype `Cx.cdot_err`). -/
  tensorDot_error_le {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorDot (Ks := Ks) xs xmap ys ymap
    let x' := fun j : FinHTuple shape => RCOps.toComplex (xs.atLayout xmap j)
    let y' := fun j : FinHTuple shape => RCOps.toComplex (ys.atLayout ymap j)
    RCOps.IsFinite s → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex s - ∑ j : Fin N, (starRingEnd ℂ) (x' (fromFin j)) * y' (fromFin j)‖ ≤
      Real.sqrt 2 * γ (N + 1) * ∑ j : Fin N, ‖x' (fromFin j)‖ * ‖y' (fromFin j)‖ +
        cdotAbsErr R N

  /-- `‖fl(a xᵢ) - a xᵢ‖ ≤ μ ‖a‖ ‖xᵢ‖ + κ`. -/
  tensorScal_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (i : FinHTuple shape) :
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (TensorRingOps.tensorScal (Ks := Ks) a xs xmap hxmap).atLayout xmap i
    let a' := RCOps.toComplex a
    let x' := RCOps.toComplex (xs.atLayout xmap i)
    RCOps.IsFinite out → Rounding.GammaValid (unitRoundoff R) 2 →
    ‖RCOps.toComplex out - a' * x'‖ ≤ μ * ‖a'‖ * ‖x'‖ + κ

  /-- `‖fl(yᵢ xᵢ) - yᵢ xᵢ‖ ≤ μ ‖yᵢ‖ ‖xᵢ‖ + κ`. -/
  tensorMul_error_le {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (TensorRingOps.tensorMul (Ks := Ks) xs xmap ys ymap hymap).atLayout ymap i
    let x' := RCOps.toComplex (xs.atLayout xmap i)
    let y' := RCOps.toComplex (ys.atLayout ymap i)
    RCOps.IsFinite out → Rounding.GammaValid (unitRoundoff R) 2 →
    ‖RCOps.toComplex out - y' * x'‖ ≤ μ * ‖y'‖ * ‖x'‖ + κ

  /-- `‖fl(yᵢ + a xᵢ) - (yᵢ + a xᵢ)‖ ≤ ((1 + u)(1 + μ) - 1) ‖a‖ ‖xᵢ‖ + u ‖yᵢ‖ + (1 + u) κ`. -/
  tensorAxpy_error_le {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    let u := unitRoundoff R
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (TensorRingOps.tensorAxpy (Ks := Ks) a xs xmap ys ymap hymap).atLayout ymap i
    let a' := RCOps.toComplex a
    let x' := RCOps.toComplex (xs.atLayout xmap i)
    let y' := RCOps.toComplex (ys.atLayout ymap i)
    RCOps.IsFinite out → Rounding.GammaValid u 2 →
    ‖RCOps.toComplex out - (y' + a' * x')‖ ≤
      ((1 + u) * (1 + μ) - 1) * ‖a'‖ * ‖x'‖ + u * ‖y'‖ + (1 + u) * κ

  /-- The same as `tensorAxpy_error_le`, with `x` read at `srcMap i` and `y` at `dstMap i` of the
  same tensor. -/
  tensorAxpySelf_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (i : FinHTuple shape) :
    let u := unitRoundoff R
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (TensorRingOps.tensorAxpySelf (Ks := Ks) a data srcMap dstMap hdst h).atLayout
      dstMap i
    let a' := RCOps.toComplex a
    let x' := RCOps.toComplex (data.atLayout srcMap i)
    let y' := RCOps.toComplex (data.atLayout dstMap i)
    RCOps.IsFinite out → Rounding.GammaValid u 2 →
    ‖RCOps.toComplex out - (y' + a' * x')‖ ≤
      ((1 + u) * (1 + μ) - 1) * ‖a'‖ * ‖x'‖ + u * ‖y'‖ + (1 + u) * κ

  /-- `‖fl(Aᵢⱼ + α xᵢ yⱼ) - (Aᵢⱼ + α xᵢ yⱼ)‖
  ≤ ((1 + u)(1 + μ)² - 1) ‖α‖ ‖xᵢ‖ ‖yⱼ‖ + u ‖Aᵢⱼ‖ + (1 + u)((1 + μ) ‖yⱼ‖ + 1) κ`. -/
  tensorGer_error_le {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) (i : FinHTuple rows) (j : FinHTuple cols) :
    let u := unitRoundoff R
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (TensorRingOps.tensorGer (Ks := Ks) alpha x xmap y ymap A amap hamap).atLayout amap
      (i.prod j)
    let α' := RCOps.toComplex alpha
    let x' := RCOps.toComplex (x.atLayout xmap i)
    let y' := RCOps.toComplex (y.atLayout ymap j)
    let A' := RCOps.toComplex (A.atLayout amap (i.prod j))
    RCOps.IsFinite out → Rounding.GammaValid u 2 →
    ‖RCOps.toComplex out - (A' + α' * x' * y')‖ ≤
      ((1 + u) * (1 + μ) ^ 2 - 1) * ‖α'‖ * ‖x'‖ * ‖y'‖ + u * ‖A'‖ +
        (1 + u) * ((1 + μ) * ‖y'‖ + 1) * κ

  /-- `‖fl(α Σⱼ Aᵢⱼ xⱼ + β yᵢ) - (α Σⱼ Aᵢⱼ xⱼ + β yᵢ)‖
  ≤ ((1+u)(1+μ)(1+√2 γ(N+1)) - 1) ‖α‖ Σⱼ ‖Aᵢⱼ‖ ‖xⱼ‖ + ((1+u)(1+μ) - 1) ‖β‖ ‖yᵢ‖
  + (1+u)((1+μ) ‖α‖ cdotAbsErr R N + 2κ)`, `N = cols.numel`. -/
  tensorGemv_error_le {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (i : FinHTuple rows) :
    let N := cols.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (TensorRingOps.tensorGemv (Ks := Ks) alpha beta A amap x xmap y ymap hymap).atLayout
      ymap i
    let α' := RCOps.toComplex alpha
    let β' := RCOps.toComplex beta
    let A' := fun j : FinHTuple cols => RCOps.toComplex (A.atLayout amap (i.prod j))
    let x' := fun j : FinHTuple cols => RCOps.toComplex (x.atLayout xmap j)
    let y' := RCOps.toComplex (y.atLayout ymap i)
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - (α' * ∑ j : Fin N, A' (fromFin j) * x' (fromFin j) + β' * y')‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ j : Fin N, ‖A' (fromFin j)‖ * ‖x' (fromFin j)‖ +
        ((1 + u) * (1 + μ) - 1) * ‖β'‖ * ‖y'‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ)

  /-- The `tensorGemv_error_le` bound entrywise for `C ← α A B + β C`, with `N = ks.numel`. -/
  tensorGemm_error_le {an bn cn : Nat} {ri rj rk : Rank} {is : Shape ri} {js : Shape rj}
    {ks : Shape rk}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (TensorRingOps.tensorGemm (Ks := Ks) alpha beta A amap B bmap C cmap hcmap).atLayout
      cmap (i.prod j)
    let α' := RCOps.toComplex alpha
    let β' := RCOps.toComplex beta
    let A' := fun k : FinHTuple ks => RCOps.toComplex (A.atLayout amap (i.prod k))
    let B' := fun k : FinHTuple ks => RCOps.toComplex (B.atLayout bmap (k.prod j))
    let C' := RCOps.toComplex (C.atLayout cmap (i.prod j))
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - (α' * ∑ k : Fin N, A' (fromFin k) * B' (fromFin k) + β' * C')‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ k : Fin N, ‖A' (fromFin k)‖ * ‖B' (fromFin k)‖ +
        ((1 + u) * (1 + μ) - 1) * ‖β'‖ * ‖C'‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ)

namespace LawfulRoundingComplexTensorRingOps

variable {Ks : Type} {K : Type} {R : outParam Type} [ROps R] [ToReal R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K] [LawfulRoundingComplexTensorRingOps Ks K]

/-- `tensorDot_error_le` at the identity layouts of two vectors `Tensor K (Fin N)`, with sums over
`Fin N` of the entries: `‖fl(Σ conj xₖ yₖ) - Σ conj x̃ₖ ỹₖ‖ ≤ √2 γ(N+1) Σ ‖x̃ₖ‖ ‖ỹₖ‖ + cdotAbsErr R N`,
where `z̃ = RCOps.toComplex z`. -/
theorem tensorDot_id_error_le {N : Nat} (xs ys : Tensor K (Fin N)) :
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorDot (Ks := Ks) xs (Layout.id h(N)) ys (Layout.id h(N))
    let x' := fun k : Fin N => RCOps.toComplex xs[k]
    let y' := fun k : Fin N => RCOps.toComplex ys[k]
    RCOps.IsFinite s → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex s - ∑ k : Fin N, (starRingEnd ℂ) (x' k) * y' k‖ ≤
      Real.sqrt 2 * γ (N + 1) * ∑ k : Fin N, ‖x' k‖ * ‖y' k‖ + cdotAbsErr R N := by
  intro u γ s x' y' hfin hn
  have hnum : (h(N) : Shape _).numel = N := by simp
  have hd := tensorDot_error_le (Ks := Ks) (K := K) xs (Layout.id h(N)) ys (Layout.id h(N))
    hfin (by rwa [hnum])
  simp only at hd
  rw [(FinHTuple.sum_fromFin _ _).trans
      (Tensor.sum_id_atLayout xs ys fun a b =>
        (starRingEnd ℂ) (RCOps.toComplex a) * RCOps.toComplex b),
    (FinHTuple.sum_fromFin _ _).trans
      (Tensor.sum_id_atLayout xs ys fun a b => ‖RCOps.toComplex a‖ * ‖RCOps.toComplex b‖),
    hnum] at hd
  exact hd

end LawfulRoundingComplexTensorRingOps

end NumLean
