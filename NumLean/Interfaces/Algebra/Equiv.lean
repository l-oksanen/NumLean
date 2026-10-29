module

public import Mathlib.Logic.Equiv.Basic
public import NumLean.Interfaces.Algebra

@[expose] public section

namespace NumLean

namespace AddGroupOps

@[reducible, inline]
def ofEquiv (e : X ≃ Y) [AddGroupOps X] [Add Y] [Sub Y] [Neg Y] [Zero Y] :
    AddGroupOps Y where
  nsmul n y := e (n • e.symm y)
  zsmul n y := e (n • e.symm y)

end AddGroupOps

namespace GroupOps

@[reducible, inline]
def ofEquiv (e : X ≃ Y) [GroupOps X] [Mul Y] [Div Y] [Inv Y] [One Y] : GroupOps Y where
  npow n y := e (e.symm y ^ n)
  zpow n y := e (e.symm y ^ n)

end GroupOps

end NumLean
