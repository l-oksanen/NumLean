module

public import NumLean.Data.Sigma
public import NumLean.Interfaces.HasFlatRepr.Equiv
public import NumLean.Interfaces.HasFlatRepr.Prod

@[expose] public section

namespace NumLean

namespace HasFlatRepr

instance {X : Type} {Y : Type} {Ks : Type} {K : Type} {nX nY : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [HasFlatRepr Y Ks nY] :
    HasFlatRepr ((_ : X) × Y) Ks (nX + nY) :=
  HasFlatRepr.ofEquiv Ks (Equiv.sigmaEquivProd X Y).symm

end HasFlatRepr

end NumLean
