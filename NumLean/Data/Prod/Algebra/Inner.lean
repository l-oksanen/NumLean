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

end NumLean
