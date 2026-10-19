module

public import NumLean.Interfaces.Algebra.NormedField.Lawful
public import NumLean.Data.Prod.Algebra.NormedRing
public import NumLean.Data.Prod.Algebra.Field

@[expose] public section

namespace NumLean

/- Operations only: `LawfulNormedFieldOps` never held on a product (zero divisors break
`LawfulFieldOps`, and `rnorm_mul` fails on `(1, 0) * (0, 1)` for both the max and the L2 norm). -/
instance instNormedFieldOpsProd {R A B : Type _} [NormedFieldOps R A] [NormedFieldOps R B]
    [ROps R] : NormedFieldOps R (A × B) where

end NumLean
