/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.AdaptiveFloat.Ops
public import NumLean.Scalar.AdaptiveFloat.InputRange
public import NumLean.Scalar.AdaptiveFloat.Within
public import NumLean.Scalar.Internal.AdaptiveFloat.Grow
public import NumLean.Scalar.Internal.AdaptiveFloat.Mul
public import NumLean.Scalar.Internal.AdaptiveFloat.Sign
public import NumLean.Scalar.Internal.AdaptiveFloat.Sum
/-!
# Specifications of the adaptive-float operations

Tier 1: what the operations of `NumLean/Scalar/AdaptiveFloat.lean` guarantee. The side conditions
(`Within`, `ProductExact`, `FitsMargin`, `GrowBudget`, `ExactResult`) are in
`NumLean/Scalar/AdaptiveFloat/Within.lean`, the input ranges of the determinant in
`NumLean/Scalar/AdaptiveFloat/InputRange.lean`, the basic lemmas in
`NumLean/Scalar/AdaptiveFloatLemmas.lean`.

* `grow_spec` (Shewchuk 1997, Theorem 10): for a nonoverlapping `e`, a finite `b` and
  `GrowMargin e b`, `grow e b` is nonoverlapping and has value `e.eval + toReal b`.
  `size_grow_le`: at most one more component; `onGrid_grow`: a common grid is kept;
  `magSum_grow_le`: the magnitude sum grows by at most `growFactor F`.
* `sign_eq_sign_eval`: for a nonoverlapping `e`, `e.sign = SignType.sign e.eval`;
  `eval_eq_zero_iff`: `e.eval = 0 ↔ e.size = 0`.
* `isNonoverlapping_iff`: `isNonoverlapping` decides `Nonoverlapping`.
* `sum_spec`, `neg_spec`, `sub_spec`, `scale_spec`, `mul_spec`: the graded exactness theorems. On
  values `Within U g` (nonoverlapping, on the grid `2 ^ g`, magnitude sum at most `2 ^ U`) and
  under the side conditions, the result is exact and `Within` the graded exponents: `sum_spec` gives
  `Within (max U₁ U₂ + 2) (min g₁ g₂)` and the value `e.eval + f.eval`, `mul_spec` gives
  `Within (U₁ + U₂ + 1) (g₁ + g₂)` and the value `e.eval * f.eval`. A computation other than a
  determinant grades itself by composing these along its own expression tree.
  The side conditions are named in `Within.lean`: `ProductExact F g` (a nonzero product on the grid
  `2 ^ g` is exactly representable by `twoProd`), `FitsMargin F V` (`2 ^ (V + 2)` fits in the format) and
  `GrowBudget F k` (at most `2 ^ (p - 4)` calls of `grow`). `grow_spec` needs no round-to-even and no
  hypothesis on the precision: only that the rounding is to a nearest float.

The proofs are the namesakes in `NumLean.Internal.AdaptiveFloat`, in
`NumLean/Scalar/Internal/AdaptiveFloat/{Grow,Sign,Sum,Mul}.lean`; `eval_eq_zero_iff`,
`isNonoverlapping_iff` and `sub_spec` are proved here.
-/

@[expose] public section

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

/-! ### Definitional equations of the instances of `AdaptiveFloat/Ops.lean` -/

section Instances

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

theorem Lemmas.toReal_eq_eval (e : AdaptiveFloat F) : toReal e = e.eval := rfl

open NumLean.AdaptiveFloat.Lemmas

omit [ROps F] [IEEEBinary F] in
@[simp] theorem Lemmas.zero_def : (0 : AdaptiveFloat F) = empty := rfl
omit [IEEEBinary F] in
@[simp] theorem Lemmas.one_def : (1 : AdaptiveFloat F) = ofFloat 1 := rfl

omit [IEEEBinary F] in
/-- The square is the product, with the same components. -/
theorem Lemmas.npow_two (e : AdaptiveFloat F) : e ^ 2 = e * e := rfl

omit [IEEEBinary F] in
/-- The cube is the products in this order, with the same components. -/
theorem Lemmas.npow_three (e : AdaptiveFloat F) : e ^ 3 = e * e * e := rfl

@[simp] theorem Lemmas.eval_zero : (0 : AdaptiveFloat F).eval = 0 := eval_empty

theorem Lemmas.within_zero {U g : ℤ} : Within U g (0 : AdaptiveFloat F) := within_empty

@[simp] theorem Lemmas.eval_one : (1 : AdaptiveFloat F).eval = 1 := by
  rw [one_def, eval_ofFloat isFinite_one, toReal_one]

theorem Lemmas.nonoverlapping_one : (1 : AdaptiveFloat F).Nonoverlapping :=
  nonoverlapping_ofFloat isFinite_one

omit [IEEEBinary F] in
theorem Lemmas.zero_add_eq (f : AdaptiveFloat F) : (0 : AdaptiveFloat F) + f = f := sum_empty_left f

end Instances

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-! ### `grow` -/

/-- **Grow-Expansion is exact and keeps the invariant** (Shewchuk 1997, Theorem 10). If `e` is
nonoverlapping, `b` is finite and nothing overflows (`GrowMargin e b`), then `grow e b` is
nonoverlapping and its value is exactly `e.eval + toReal b`. Zeros are eliminated (the field
`Rounding.Nonoverlapping.ne_zero`), and increasing magnitude follows from the chain
(`Rounding.BelowGrid.abs_lt_abs`). No round-to-even and no
hypothesis on `precision F` is needed: the proof only uses that the `twoSum` rounding is to a
nearest float. -/
theorem Lemmas.grow_spec {e : AdaptiveFloat F} {b : F} (he : e.Nonoverlapping) (hb : ROps.IsFinite b)
    (hm : GrowMargin e b) : (grow e b).Nonoverlapping ∧ (grow e b).eval = e.eval + toReal b :=
  Internal.AdaptiveFloat.grow_spec he hb hm

omit [IEEEBinary F] in
/-- `grow` adds at most one component. -/
theorem Lemmas.size_grow_le (e : AdaptiveFloat F) (b : F) : (grow e b).size ≤ e.size + 1 :=
  Internal.AdaptiveFloat.size_grow_le e b

/-- `grow` keeps a common grid: if `e` and `b` are on `2 ^ k`, so is `grow e b`. -/
theorem Lemmas.onGrid_grow {e : AdaptiveFloat F} {b : F} {k : ℤ} (he : e.Nonoverlapping)
    (hb : ROps.IsFinite b) (hm : GrowMargin e b) (heg : ∀ x ∈ e.values, Rounding.OnGrid k x)
    (hbg : Rounding.OnGrid k (toReal b)) : ∀ x ∈ (grow e b).values, Rounding.OnGrid k x :=
  Internal.AdaptiveFloat.onGrid_grow he hb hm heg hbg

/-- **The magnitude bound of `grow`**: `magSum (grow e b) ≤ (1 + 2 ^ (3 - p)) (magSum e + |b|)`. -/
theorem Lemmas.magSum_grow_le {e : AdaptiveFloat F} {b : F} (he : e.Nonoverlapping)
    (hb : ROps.IsFinite b) (hm : GrowMargin e b) :
    (grow e b).magSum ≤ growFactor F * (e.magSum + |toReal b|) :=
  Internal.AdaptiveFloat.magSum_grow_le he hb hm

/-! ### `sign` -/

/-- The sign of the value is the sign of the last component. -/
theorem Lemmas.sign_eq_sign_eval {e : AdaptiveFloat F} (he : e.Nonoverlapping) :
    e.sign = SignType.sign e.eval :=
  Internal.AdaptiveFloat.sign_eq_sign_eval he

/-- The value is `0` iff there are no components. -/
theorem Lemmas.eval_eq_zero_iff {e : AdaptiveFloat F} (he : e.Nonoverlapping) :
    e.eval = 0 ↔ e.size = 0 := by
  have h := Rounding.Nonoverlapping.sum_eq_zero_iff (l := e.values) he
  unfold eval
  rw [h]
  simp only [values, List.map_eq_nil_iff]
  rw [size, ← length_toList]
  exact List.length_eq_zero_iff.symm

/-! ### `isNonoverlapping` -/

/-- `isNonoverlapping` decides `Nonoverlapping`. -/
theorem Lemmas.isNonoverlapping_iff (e : AdaptiveFloat F) :
    e.isNonoverlapping = true ↔ e.Nonoverlapping := by
  have hv : e.values = (e.toList.map IEEEBinary.toRat).map (fun q : ℚ => (q : ℝ)) := by
    simp [values, List.map_map, Function.comp_def, IEEEBinary.cast_toRat]
  unfold Nonoverlapping
  rw [hv, Rounding.nonoverlapping_map_cast_iff]
  simp [isNonoverlapping]

/-! ### `sum`, `neg`, `sub` -/

section Graded

variable {e f : AdaptiveFloat F} {U₁ U₂ g₁ g₂ : ℤ}

/-- **`sum` is exact and graded.** If `e` is `Within U₁ g₁` and `f` is `Within U₂ g₂`, `f` has at
most `2 ^ (p - 4)` components (`GrowBudget`) and the magnitude fits (`FitsMargin`), then `sum e f`
is `Within (max U₁ U₂ + 2) (min g₁ g₂)` and has value `e.eval + f.eval`. -/
theorem Lemmas.sum_spec (he : Within U₁ g₁ e)
    (hf : Within U₂ g₂ f) (hV : FitsMargin F (max U₁ U₂ + 2)) (hk : GrowBudget F f.size) :
    Within (max U₁ U₂ + 2) (min g₁ g₂) (sum e f) ∧ (sum e f).eval = e.eval + f.eval :=
  Internal.AdaptiveFloat.sum_spec he hf hV hk

/-- **`neg` is exact and keeps the grading.** -/
theorem Lemmas.neg_spec {U g : ℤ} (he : Within U g e) :
    Within U g (neg e) ∧ (neg e).eval = -e.eval :=
  Internal.AdaptiveFloat.neg_spec he

/-- **`sub` is exact and graded**, with the same hypotheses and exponents as `sum_spec`. -/
theorem Lemmas.sub_spec (he : Within U₁ g₁ e)
    (hf : Within U₂ g₂ f) (hV : FitsMargin F (max U₁ U₂ + 2)) (hk : GrowBudget F f.size) :
    Within (max U₁ U₂ + 2) (min g₁ g₂) (sub e f) ∧ (sub e f).eval = e.eval - f.eval := by
  obtain ⟨hn, hne⟩ := neg_spec hf
  have hk' : GrowBudget F (neg f).size := by rw [size_neg]; exact hk
  obtain ⟨hs, hse⟩ := sum_spec he hn hV hk'
  exact ⟨hs, by rw [sub, hse, hne]; ring⟩

/-! ### `scale`, `mul` -/

/-- **`scale` is exact and graded.** If `e` is `Within U₁ g₁`, `b` is a finite float of magnitude
at most `2 ^ U₂` on the grid `2 ^ g₂`, the products are above the exact range
(`ProductExact F (g₁ + g₂)`), the magnitude fits (`FitsMargin`) and the `2 * e.size + 1` calls of
`grow` are within budget (`GrowBudget`), then `scale e b` is nonoverlapping, on the grid
`2 ^ (g₁ + g₂)`, has value `e.eval * toReal b`, magnitude sum at most
`growFactor F ^ (2 * e.size + 1) * (e.magSum * |toReal b|)`, and at most `2 * e.size` components. -/
theorem Lemmas.scale_spec {b : F} (he : Within U₁ g₁ e)
    (hb : ROps.IsFinite b) (hbU : |toReal b| ≤ 2 ^ U₂) (hbg : Rounding.OnGrid g₂ (toReal b))
    (hexact : ProductExact F (g₁ + g₂)) (hV : FitsMargin F (U₁ + U₂ + 1))
    (hk : GrowBudget F (2 * e.size + 1)) :
    ExactResult (g₁ + g₂) (e.eval * toReal b)
      (growFactor F ^ (2 * e.size + 1) * (e.magSum * |toReal b|)) (2 * e.size) (scale e b) :=
  Internal.AdaptiveFloat.scale_spec he hb hbU hbg hexact hV hk

/-- **`mul` is exact and graded.** If `e` is `Within U₁ g₁` and `f` is `Within U₂ g₂`, nonzero
products are above the exact range (`ProductExact F (g₁ + g₂)`), the magnitude fits (`FitsMargin`)
and the `grow` calls are within budget (`GrowBudget`), then `mul e f` is
`Within (U₁ + U₂ + 1) (g₁ + g₂)` and has value `e.eval * f.eval`.

`mul` makes at most `4 * e.size * f.size` calls of `grow`. The `+ 1` of the budget pays for the split
of a product by `twoProd`, whose parts may exceed the product by a factor `growFactor F`. The `+ 1` of
the exponent pays for the growth of the magnitude sum along the calls (`GrowBudget.growFactor_pow_le`).
The sharper form is `mul_bound`. -/
theorem Lemmas.mul_spec (he : Within U₁ g₁ e)
    (hf : Within U₂ g₂ f) (hexact : ProductExact F (g₁ + g₂)) (hV : FitsMargin F (U₁ + U₂ + 1))
    (hk : GrowBudget F (4 * e.size * f.size + 1)) :
    Within (U₁ + U₂ + 1) (g₁ + g₂) (mul e f) ∧ (mul e f).eval = e.eval * f.eval :=
  Internal.AdaptiveFloat.mul_spec he hf hexact hV hk

end Graded

end AdaptiveFloat

end NumLean
