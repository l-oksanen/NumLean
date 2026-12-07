/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Equiv.Basic
public import NumLean.Algebra.Group

/-!
# Group operations transported along an `Equiv`

Tier 2. `AddGroupOps.ofEquiv` and `GroupOps.ofEquiv` build the operation classes of `Y` from those
of `X` and an equivalence `X ≃ Y`.
-/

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
