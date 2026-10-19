module

public import NumLean.Interfaces.Algebra.RCLike.Lawful
public import NumLean.Data.Prod.Algebra.NormedGroup
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace NumLean

/-- The inner product on a product is the sum of the component inner products.

Mathlib has an `Inner` only on `WithLp 2 (E × F)` and none on `E × F`, so NumLean owns this one
(design rule 4). It is written with projections, not a pattern match, so that it unfolds on
variables. -/
instance instInnerProd {K A B : Type _} [Inner K A] [Inner K B] [Add K] : Inner K (A × B) where
  inner x y := inner K x.1 y.1 + inner K x.2 y.2

theorem inner_prod_def {𝕜 A B : Type _} [RCLike 𝕜] [Inner 𝕜 A] [Inner 𝕜 B] (x y : A × B) :
    inner 𝕜 x y = inner 𝕜 x.1 y.1 + inner 𝕜 x.2 y.2 := rfl

/-- If both components satisfy `requiv (rnorm a) ^ 2 = re ⟪a, a⟫`, so does the product, with the
L2 `rnorm` of `instRNormProd`. -/
theorem requiv_rnorm_prod_sq {𝕜 A B : Type _} [RCLike 𝕜] [RNorm A ℝ] [RNorm B ℝ]
    [LawfulDataRNorm A] [LawfulDataRNorm B] [LawfulRNormOver ℝ A] [LawfulRNormOver ℝ B]
    [Inner 𝕜 A] [Inner 𝕜 B]
    (hA : ∀ a : A, LawfulDataRNorm.requiv (E := A) (RNorm.rnorm a) ^ 2 =
      RCLike.re (inner 𝕜 a a))
    (hB : ∀ b : B, LawfulDataRNorm.requiv (E := B) (RNorm.rnorm b) ^ 2 =
      RCLike.re (inner 𝕜 b b))
    (x : A × B) :
    LawfulDataRNorm.requiv (E := A × B) (RNorm.rnorm x) ^ 2 = RCLike.re (inner 𝕜 x x) := by
  rw [requiv_rnorm_prod, Real.sq_sqrt (by positivity), hA, hB, inner_prod_def, map_add]

end NumLean
