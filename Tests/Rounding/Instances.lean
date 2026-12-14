/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Instances
public import NumLean.Rounding.FusedLemmas
public meta import NumLean.Rounding.Instances
public import NumLean.Mathlib.Rounding.SumTree

@[expose] public section

/-!
# Tests of the rounding instances at `ℝ`, `ℂ`, `Float` and `Float32`
-/

namespace NumLean.Tests.Rounding

open NumLean

-- `LawfulRoundingROps ℝ` is the generic instance for exact models
#synth LawfulRoundingROps ℝ

example : LawfulRoundingROps ℝ := LawfulROps.toLawfulRoundingROps

example : LawfulRoundingROps ℝ := inferInstance
noncomputable example : ElementaryFnAccuracy ℝ := inferInstance
example : LawfulRoundingRCOps (R := ℝ) ℂ := inferInstance

example : unitRoundoff ℝ = 0 := unitRoundoff_real
example : underflowBound ℝ = 0 := underflowBound_real

/-- The toolkit's summation bound at `ℝ` through `isRoundingModel`: every order of summation is
exact. -/
example {α : Type} (f : α → ℝ) (t : NumLean.Rounding.SumTree α) :
    |toReal (t.eval f) - t.eval (fun a => toReal (f a))| = 0 := by
  have hd : Rounding.GammaValid (unitRoundoff ℝ) t.depth := by
    rw [unitRoundoff_real]; simp [Rounding.GammaValid]
  have h := NumLean.Rounding.SumTree.eval_error_le (LawfulRoundingROps.isRoundingModel (R := ℝ))
    (f := f) t rfl hd
  rw [unitRoundoff_real] at h
  have h0 : NumLean.Rounding.gamma 0 t.depth = 0 := by simp [Rounding.gamma]
  rw [h0, zero_mul] at h
  exact le_antisymm h (abs_nonneg _)

/-! ## `Float` and `Float32` -/

example : LawfulRoundingROps Float := inferInstance
example : LawfulRoundingROps Float32 := inferInstance

/-! ### The `IEEEBinary` layer at `Float` -/

example : IEEEBinary Float := inferInstance
noncomputable example : ToReal Float := inferInstance
example : IEEEBinary.format Float = .binary64 := rfl

/-- A generic lemma of the layer, used at `Float`. -/
example {a b : Float} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    toReal (ROps.max a b) = max (toReal a) (toReal b) := IEEEBinary.toReal_max ha hb

/-! ### The `IEEEBinary` layer at `Float32` -/

example : IEEEBinary Float32 := inferInstance
noncomputable example : ToReal Float32 := inferInstance
example : IEEEBinary.format Float32 = .binary32 := rfl

/-- A generic lemma of the layer, used at `Float32`. -/
example {a b : Float32} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    toReal (ROps.min a b) = min (toReal a) (toReal b) := IEEEBinary.toReal_min ha hb

example : unitRoundoff Float = 2 ^ (-53 : ℤ) := Float64.Lemmas.unitRoundoff_eq_two_zpow
example : unitRoundoff Float32 = 2 ^ (-24 : ℤ) := Float32.Lemmas.unitRoundoff_eq_two_zpow
example : underflowBound Float = 2 ^ (-1075 : ℤ) := Float64.Lemmas.underflowBound_eq_two_zpow
example : underflowBound Float32 = 2 ^ (-150 : ℤ) := Float32.Lemmas.underflowBound_eq_two_zpow

/-- `IsFinite` is a decidable `Prop` (decided by the `Bool` test `isFinite`): `decide` proves it for a literal. -/
example : ROps.IsFinite (1 : Float) := by decide
example : ROps.IsFinite (1 : Float32) := by decide

/-- Using a bound at run time: test `isFinite` (compiled to C `isfinite`) and get the proof in the
`then` branch. The sum comes with its error bound. -/
def safeAdd (a b : Float) :
    Option {r : Float // |toReal r - (toReal a + toReal b)| ≤
      unitRoundoff Float * |toReal a + toReal b|} :=
  if h : ROps.IsFinite (a + b) then
    some ⟨a + b, LawfulRoundingROps.add_error_le h⟩
  else none

#guard (safeAdd 1 2).isSome
#guard (safeAdd 1e308 1e308).isNone
#guard (safeAdd 1 (0 / 0)).isNone

/-- The toolkit's summation bound at `Float`, through `isRoundingModel`: in any summation order,
if the computed sum is finite its error is at most `γ_d Σ |xᵢ|`. -/
example {α : Type} (f : α → Float) (t : NumLean.Rounding.SumTree α)
    (hfin : ROps.IsFinite (t.eval f)) (hd : Rounding.GammaValid (unitRoundoff Float) t.depth) :
    |toReal (t.eval f) - t.eval (fun a => toReal (f a))| ≤
      NumLean.Rounding.gamma (unitRoundoff Float) t.depth *
        t.eval (fun a => |toReal (f a)|) :=
  NumLean.Rounding.SumTree.eval_error_le (LawfulRoundingROps.isRoundingModel (R := Float)) t
    hfin hd

example {α : Type} (f : α → Float32) (t : NumLean.Rounding.SumTree α)
    (hfin : ROps.IsFinite (t.eval f)) (hd : Rounding.GammaValid (unitRoundoff Float32) t.depth) :
    |toReal (t.eval f) - t.eval (fun a => toReal (f a))| ≤
      NumLean.Rounding.gamma (unitRoundoff Float32) t.depth *
        t.eval (fun a => |toReal (f a)|) :=
  NumLean.Rounding.SumTree.eval_error_le (LawfulRoundingROps.isRoundingModel (R := Float32)) t
    hfin hd

/-! ### Fused multiply-add -/

/-- The `fma` law at `Float`, with `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`: one rounding of `a * b + c`. -/
example (a b c : Float) (h : ROps.IsFinite (ROps.fma a b c)) :
    |toReal (ROps.fma a b c) - (toReal a * toReal b + toReal c)| ≤
      2 ^ (-53 : ℤ) * |toReal a * toReal b + toReal c| + 2 ^ (-1075 : ℤ) := by
  have := LawfulRoundingROps.fma_error_le h
  rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this

example (a b c : Float32) (h : ROps.IsFinite (ROps.fma a b c)) :
    ROps.IsFinite a ∧ ROps.IsFinite b ∧ ROps.IsFinite c := LawfulRoundingROps.isFinite_fma h

/-- `fma` is exact at `ℝ`. -/
example (a b c : ℝ) : |toReal (ROps.fma a b c) - (toReal a * toReal b + toReal c)| ≤ 0 := by
  have := LawfulRoundingROps.fma_error_le (R := ℝ) (a := a) (b := b) (c := c) (LawfulROps.isFinite _)
  rwa [unitRoundoff_real, underflowBound_real, zero_mul, add_zero] at this

/-- The fused sum is the kernel recursion (`Update.fmaSum`, `Gemm.entry`): it unfolds by `rfl`. -/
example (a b : ℕ → Float) (n : ℕ) :
    Rounding.fmaSum a b 0 (n + 1) = ROps.fma (a n) (b n) (Rounding.fmaSum a b 0 n) := rfl

/-- The fused sum at `Float32`: a finite result is within `γₙ Σ |aₖ bₖ| + (1 + γₙ₋₁) n η` of the
exact sum. -/
example (a b : ℕ → Float32) (n : ℕ) (hfin : ROps.IsFinite (Rounding.fmaSum a b 0 n))
    (hn : Rounding.GammaValid (unitRoundoff Float32) n) :
    |toReal (Rounding.fmaSum a b 0 n) - ∑ k ∈ Finset.range n, toReal (a k) * toReal (b k)| ≤
      Rounding.gamma (unitRoundoff Float32) n * ∑ k ∈ Finset.range n, |toReal (a k) * toReal (b k)|
        + Rounding.loopUnderflow (unitRoundoff Float32) (underflowBound Float32) n :=
  Rounding.Lemmas.fmaSum_zero_error_le a b n hfin hn

/-- The fused sum is exact at `ℝ`. -/
example (a b : ℕ → ℝ) (n : ℕ) :
    Rounding.fmaSum a b 0 n = ∑ k ∈ Finset.range n, a k * b k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rounding.fmaSum, ih, Finset.sum_range_succ, add_comm]; rfl

/-! ## `Complex64` and `Complex32` -/

example : LawfulRoundingRCOps (R := Float) Complex64 := inferInstance
example : LawfulRoundingRCOps (R := Float32) Complex32 := inferInstance

/-- The real part of a `Complex64` product with the constants of `Float` filled in: `u = 2⁻⁵³`,
`η = 2⁻¹⁰⁷⁵`. -/
example (z w : Complex64) (h : ROps.IsFinite (RCOps.re (R := Float) (z * w))) :
    |toReal (RCOps.re (R := Float) (z * w)) -
        (toReal (RCOps.re (R := Float) z) * toReal (RCOps.re (R := Float) w) -
          toReal (RCOps.im (R := Float) z) * toReal (RCOps.im (R := Float) w))| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) 2 *
          (|toReal (RCOps.re (R := Float) z) * toReal (RCOps.re (R := Float) w)| +
            |toReal (RCOps.im (R := Float) z) * toReal (RCOps.im (R := Float) w)|) +
        2 * (1 + 2 ^ (-53 : ℤ)) * 2 ^ (-1075 : ℤ) := by
  have := LawfulRoundingRCOps.re_mul_error_le (R := Float) z w h
  rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this

/-! ## Small powers -/

section SmallPow

variable {R K : Type} [ROps R] [ToReal R] [LawfulRoundingROps R] [RCOps R K] [LawfulRoundingRCOps (R := R) K]

/-- A generic proof rewrites `x ^ 2` with the law of the class: `fl(x ^ 2 + y)` errs by two roundings. -/
example (x y : R) (h : ROps.IsFinite (x ^ 2 + y)) :
    |toReal (x ^ 2 + y) - (toReal x ^ 2 + toReal y)| ≤
      unitRoundoff R * |toReal (x ^ 2) + toReal y| + (unitRoundoff R * toReal x ^ 2 + underflowBound R) := by
  have h1 := LawfulRoundingROps.add_error_le h
  have h2 := LawfulRoundingROps.npow_two_error_le (LawfulRoundingROps.isFinite_add h).1
  rw [abs_le] at *
  constructor <;> linarith

example (x : R) : x ^ 2 = x * x := LawfulRoundingROps.npow_two x
example (z : K) : z ^ 2 = z * z := LawfulRoundingRCOps.npow_two z
example (z : K) : z ^ 3 = z * z * z := LawfulRoundingRCOps.npow_three z

end SmallPow

example (x : Float) : x ^ 2 = x * x := LawfulRoundingROps.npow_two x
example (x : Float32) : x ^ 3 = x * x * x := LawfulRoundingROps.npow_three x
example (z : Complex64) : z ^ 2 = z * z := LawfulRoundingRCOps.npow_two z
example (z : Complex32) : z ^ 3 = z * z * z := LawfulRoundingRCOps.npow_three z
example (x : ℝ) : MonoidOps.npow 2 x = x * x := LawfulRoundingROps.npow_two x
example (z : ℂ) : MonoidOps.npow 3 z = z * z * z := LawfulRoundingRCOps.npow_three (R := ℝ) z

/-- The cube at `Float` with the constants filled in. -/
example (x : Float) (h : ROps.IsFinite (x ^ 3)) :
    |toReal (x ^ 3) - toReal x ^ 3| ≤ Rounding.gamma (2 ^ (-53 : ℤ)) 2 * |toReal x| ^ 3 +
      ((1 + 2 ^ (-53 : ℤ)) * |toReal x| + 1) * 2 ^ (-1075 : ℤ) := by
  have := LawfulRoundingROps.npow_three_error_le h IEEEBinary.gammaValid_two
  rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this

/-- The real part of a `Complex64` square. -/
example (z : Complex64) (h : ROps.IsFinite (RCOps.re (R := Float) (z ^ 2))) :
    |toReal (RCOps.re (R := Float) (z ^ 2)) - (toReal z.re ^ 2 - toReal z.im ^ 2)| ≤
      Rounding.gamma (unitRoundoff Float) 2 * (toReal z.re ^ 2 + toReal z.im ^ 2) +
        2 * (1 + unitRoundoff Float) * underflowBound Float :=
  LawfulRoundingRCOps.re_npow_two_error_le z h

/-- `Nat.cast` at `Float` (SciLean gap N28): the literal law, with `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`. -/
example (n : ℕ) (h : ROps.IsFinite (n : Float)) :
    |toReal (n : Float) - n| ≤ 2 ^ (-53 : ℤ) * n + 2 ^ (-1075 : ℤ) := by
  have := LawfulRoundingROps.natCast_error_le h
  rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this

/-- `Nat.cast` is exact at `ℝ`. -/
example (n : ℕ) : |toReal (n : ℝ) - n| ≤ 0 := by
  have := LawfulRoundingROps.natCast_error_le (R := ℝ) (n := n) (LawfulROps.isFinite _)
  rwa [unitRoundoff_real, underflowBound_real, zero_mul, add_zero] at this

end NumLean.Tests.Rounding
