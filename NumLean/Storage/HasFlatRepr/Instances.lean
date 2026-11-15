module

public import NumLean.Meta.Deriving.Algebra.SigmaOps
public import NumLean.Storage.HasFlatRepr.Equiv
public import NumLean.Storage.Internal.HasFlatReprProd

/-!
# Instances of `HasFlatRepr` for sigma types

The instance of the non-dependent sigma type `(_ : X) × Y`, through `HasFlatRepr.ofEquiv` and the
product instance. The other instances of the class `HasFlatRepr` (`NumLean/Storage/HasFlatRepr.lean`)
are the scalar `R` there, the product `X × Y` in `NumLean/Storage/Internal/HasFlatReprProd.lean`,
`Unit` and the structures derived by `deriving HasFlatRepr` in
`NumLean/Storage/Internal/HasFlatReprDeriving.lean`, and the types isomorphic to `Fin n → K` built
by `HasFlatRepr.ofFlatFn` in `NumLean/Storage/Internal/OfFlatFn.lean`.
-/

@[expose] public section

namespace NumLean

namespace HasFlatRepr

instance {X : Type} {Y : Type} {Ks : Type} {K : Type} {nX nY : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [HasFlatRepr Y Ks nY] :
    HasFlatRepr ((_ : X) × Y) Ks (nX + nY) :=
  HasFlatRepr.ofEquiv Ks (Equiv.sigmaEquivProd X Y).symm

end HasFlatRepr

end NumLean
