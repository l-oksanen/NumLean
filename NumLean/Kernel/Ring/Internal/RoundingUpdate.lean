/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ring.Internal.Entries
public import NumLean.Rounding.FusedLemmas
public import NumLean.Rounding.Interface

/-!
# The rounding errors of the updates

For a real scalar with `LawfulRoundingROps` (the floats, and the exact models with `u = η = 0`), the bounds of
`LawfulRoundingTensorRingOps` for the operations of `NumLean/Kernel/Ops/` whose entries are one expression:
`scal_error_le`, `mul_error_le`, `axpy_error_le`, `gerGathered_error_le`, and `axpySelfRef_error_le` for
`Ops.axpySelfRef` (the form of `axpySelf` by a gather, `Ops/Internal/Update.lean`). Each is the entry of the operation
in every model (`Ring/Internal/Entries.lean`) and a bound
of `NumLean/Rounding/FusedLemmas.lean`.

`scatterOptValue_mul_error_le`: the entry a product stores at a destination, `α * acc` or the fused `β * c + α * acc`, for an
accumulator `acc` with the bound of a fused sum (for `Ring/Internal/RoundingReduce.lean`,
`Ring/Internal/RoundingGemm.lean`).

The bounds of the operations themselves are in `Ring/RoundingLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas NumLean.Rounding NumLean.LawfulRoundingROps

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] [ToReal R] [LawfulRoundingROps R]

/-- `scal`: `|fl(a xᵢ) - a xᵢ| ≤ u |a xᵢ| + η` at the scaled entries. -/
theorem scal_error_le {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let out := (scal a xs xmap hx).atLayout xmap i
    let exact := toReal a * toReal (xs.atLayout xmap i)
    ROps.IsFinite out → |toReal out - exact| ≤ u * |exact| + η := by
  intro u η out exact hfin
  have e : out = _ := atLayout_scal a xs xmap hx i
  rw [e] at hfin ⊢
  exact mul_error_le hfin

/-- `mul`: `|fl(yᵢ xᵢ) - yᵢ xᵢ| ≤ u |yᵢ xᵢ| + η` at the destination entries. -/
theorem mul_error_le {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let out := (mul xs xmap ys ymap hymap).atLayout ymap i
    let exact := toReal (ys.atLayout ymap i) * toReal (xs.atLayout xmap i)
    ROps.IsFinite out → |toReal out - exact| ≤ u * |exact| + η := by
  intro u η out exact hfin
  have e : out = _ := atLayout_mul xs xmap ys ymap hymap i
  rw [e] at hfin ⊢
  exact LawfulRoundingROps.mul_error_le hfin

/-- `axpy` (one fused multiply-add per entry):
`|fl(yᵢ + a xᵢ) - (yᵢ + a xᵢ)| ≤ γ₂ (|a xᵢ| + |yᵢ|) + (1 + u) η`. -/
theorem axpy_error_le {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (axpy a xs xmap ys ymap hymap).atLayout ymap i
    let ax := toReal a * toReal (xs.atLayout xmap i)
    let y := toReal (ys.atLayout ymap i)
    ROps.IsFinite out → Rounding.GammaValid u 2 →
    |toReal out - (y + ax)| ≤ γ 2 * (|ax| + |y|) + (1 + u) * η := by
  intro u η γ out ax y hfin hu
  have e : out = _ := atLayout_axpy a xs xmap ys ymap hymap i
  rw [e] at hfin ⊢
  exact Rounding.Lemmas.fma_axpy_error_le hfin hu

/-- `axpySelfRef`: the bound of `axpy_error_le`, with `x` read at `srcMap i` and `y` at `dstMap i` of the same
tensor. -/
theorem axpySelfRef_error_le {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (axpySelfRef a data srcMap dstMap hd).atLayout dstMap i
    let ax := toReal a * toReal (data.atLayout srcMap i)
    let y := toReal (data.atLayout dstMap i)
    ROps.IsFinite out → Rounding.GammaValid u 2 →
    |toReal out - (y + ax)| ≤ γ 2 * (|ax| + |y|) + (1 + u) * η := by
  intro u η γ out ax y hfin hu
  have e : out = _ := atLayout_axpySelfRef a data srcMap dstMap hd i
  rw [e] at hfin ⊢
  exact Rounding.Lemmas.fma_axpy_error_le hfin hu

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- `gerGathered` (the entry is `fma (α * xᵢ) yⱼ Aᵢⱼ`):
`|fl(Aᵢⱼ + α xᵢ yⱼ) - (Aᵢⱼ + α xᵢ yⱼ)| ≤ γ₃ (|α xᵢ yⱼ| + |Aᵢⱼ|) + (1 + u) ((1 + u) |yⱼ| + 1) η`. -/
theorem gerGathered_error_le {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective)
    (i : FinHTuple rows) (j : FinHTuple cols) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (gerGathered alpha x xmap y ymap A amap ha).atLayout amap (i.prod j)
    let αxy := toReal alpha * toReal (x.atLayout xmap i) * toReal (y.atLayout ymap j)
    let a := toReal (A.atLayout amap (i.prod j))
    ROps.IsFinite out → Rounding.GammaValid u 3 →
    |toReal out - (a + αxy)| ≤
      γ 3 * (|αxy| + |a|) + (1 + u) * ((1 + u) * |toReal (y.atLayout ymap j)| + 1) * η := by
  intro u η γ out αxy a hfin hu
  have e : out = _ := atLayout_gerGathered alpha x xmap y ymap A amap ha i j
  rw [e] at hfin ⊢
  exact Rounding.Lemmas.fma_ger_error_le hfin hu

omit [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] in
/-- **The entry a product stores at a destination**, `scatterOptValue beta (α * acc) c` (`α * acc` for `beta = none`, the
fused `β * c + α * acc` for `beta = some β`), for an accumulator `acc` with the bound of a fused sum of `N` terms
(`|acc - S| ≤ γ_N T + loopUnderflow u η N`, `|S| ≤ T`):
`|fl(α S + β c) - (α S + β c)| ≤ γ_{N+2} (|α| T + |β c|) + gemvUnderflow u η N |α|`, with `β = 0` for `none`. -/
theorem scatterOptValue_mul_error_le {al acc c : R} (beta : Option R) {N : ℕ} {S T : ℝ} (hST : |S| ≤ T)
    (hacc : ROps.IsFinite acc → |toReal acc - S|
      ≤ gamma (unitRoundoff R) N * T + loopUnderflow (unitRoundoff R) (underflowBound R) N)
    (hfin : ROps.IsFinite (scatterOptValue beta (al * acc) c))
    (hn : GammaValid (unitRoundoff R) (N + 2)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let βc := (beta.map toReal).getD 0 * toReal c
    |toReal (scatterOptValue beta (al * acc) c) - (toReal al * S + βc)|
      ≤ gamma u (N + 2) * (|toReal al| * T + |βc|) + gemvUnderflow u η N |toReal al| := by
  cases beta with
  | none =>
    have key := Rounding.Lemmas.mul_fused_error_le_of_approx hST hacc hfin hn
    simpa only [scatterOptValue, Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero] using key
  | some be =>
    exact Rounding.Lemmas.fma_mul_fused_error_le_of_approx hST hacc hfin hn

end NumLean.KernelLang.Ops.Internal
