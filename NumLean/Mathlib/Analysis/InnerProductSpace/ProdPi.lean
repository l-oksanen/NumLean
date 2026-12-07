/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# `Inner` on products and pi types

Mathlib has `Inner` only on `WithLp 2 (E × F)` and `WithLp 2 (ι → E)`, so NumLean owns these two
instances: `instInnerProd` on `E × F` and `instInnerPi` on `ι → E`, both the sum of the component inner
products, with their `_def` lemmas `inner_prod_def` and `inner_pi_def`; the file imports only Mathlib. Mathlib is
reused wherever it has an instance (`Prod`'s `Add`, `Zero`, `Neg` and `SMul`, the restriction of scalars from
`ℂ`, `Inner ℝ ℝ`); where it has none, NumLean owns exactly one: these two and `instRNormProd`
(`Algebra/Prod.lean`). They are written with projections, not pattern matches, so that they
unfold on variables. The binders are the weakest that state them: `[Add K]` for the product,
`[AddCommMonoid K]` for pi.
-/

@[expose] public section

namespace NumLean

/-- The inner product on a product is the sum of the component inner products.

Mathlib has an `Inner` only on `WithLp 2 (E × F)` and none on `E × F`, so NumLean owns this one.
It is written with projections, not a pattern match, so that it unfolds on
variables. -/
instance instInnerProd {K A B : Type _} [Inner K A] [Inner K B] [Add K] : Inner K (A × B) where
  inner x y := inner K x.1 y.1 + inner K x.2 y.2

theorem inner_prod_def {𝕜 A B : Type _} [RCLike 𝕜] [Inner 𝕜 A] [Inner 𝕜 B] (x y : A × B) :
    inner 𝕜 x y = inner 𝕜 x.1 y.1 + inner 𝕜 x.2 y.2 := rfl

/-- The inner product on a pi type is the sum of the component inner products.

Mathlib has an `Inner` only on `WithLp 2 (ι → E)` and none on `ι → E`, so NumLean owns this one
like `instInnerProd`. -/
instance instInnerPi {K ι E : Type*} [Fintype ι] [Inner K E] [AddCommMonoid K] :
    Inner K (ι → E) where
  inner x y := ∑ i, inner K (x i) (y i)

theorem inner_pi_def {𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι] [Inner 𝕜 E] (x y : ι → E) :
    inner 𝕜 x y = ∑ i, inner 𝕜 (x i) (y i) := rfl

end NumLean
