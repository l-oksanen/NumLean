module

public import NumLean.Data.Scalars.AdaptiveFloat
public import NumLean.Data.Scalars.IEEE.OfBits
public import NumLean.Data.Scalars.Float64.Rounding
public import NumLean.Data.Scalars.Float32.Rounding
public meta import NumLean.Data.Scalars.AdaptiveFloat
public meta import NumLean.Data.Scalars.IEEE.OfBits
public meta import NumLean.Data.Scalars.Float64.Rounding
public meta import NumLean.Data.Scalars.Float32.Rounding

/-!
# Tests of `NumLean.Data.Scalars.AdaptiveFloat` (`Basic`)

`ofFloat a` has one component for a nonzero `a` (a subnormal included) and none for `0.0` and
`-0.0`; `grow` adds a float exactly (`1 + 1e-30` has two components, `x + (-x)` none). The exact value, read through `evalRat`, is the value of `a`. At `Float` and `Float32`.
-/

@[expose] public section

namespace NumLean.Tests.AdaptiveFloat

open NumLean

#guard (AdaptiveFloat.ofFloat (1.5 : Float)).size == 1
#guard (AdaptiveFloat.ofFloat (1.5 : Float)).evalRat == 3 / 2
#guard (AdaptiveFloat.ofFloat (0.0 : Float)).size == 0
#guard (AdaptiveFloat.ofFloat (0.0 : Float)).evalRat == 0
#guard (AdaptiveFloat.ofFloat (-0.0 : Float)).size == 0
#guard (AdaptiveFloat.ofFloat (-0.0 : Float)).evalRat == 0
#guard (AdaptiveFloat.ofFloat (Float.ofBits 1)).size == 1
#guard (AdaptiveFloat.ofFloat (Float.ofBits 1)).evalRat == 1 / 2 ^ 1074
#guard (AdaptiveFloat.ofFloat (-(Float.ofBits 1))).evalRat == -(1 / 2 ^ 1074)

#guard (AdaptiveFloat.ofFloat (1.5 : Float32)).size == 1
#guard (AdaptiveFloat.ofFloat (1.5 : Float32)).evalRat == 3 / 2
#guard (AdaptiveFloat.ofFloat (0.0 : Float32)).size == 0
#guard (AdaptiveFloat.ofFloat (0.0 : Float32)).evalRat == 0
#guard (AdaptiveFloat.ofFloat (-0.0 : Float32)).size == 0
#guard (AdaptiveFloat.ofFloat (-0.0 : Float32)).evalRat == 0
#guard (AdaptiveFloat.ofFloat (Float32.ofBits 1)).size == 1
#guard (AdaptiveFloat.ofFloat (Float32.ofBits 1)).evalRat == 1 / 2 ^ 149
#guard (AdaptiveFloat.ofFloat (-(Float32.ofBits 1))).evalRat == -(1 / 2 ^ 149)

/-! `grow` -/

#guard ((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).size == 2
#guard ((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).evalRat ==
  1 + IEEEBinary.toRat (1e-30 : Float)
#guard ((AdaptiveFloat.ofFloat (1.5 : Float)).grow (-1.5)).size == 0
#guard ((AdaptiveFloat.ofFloat (1.5 : Float)).grow (-1.5)).evalRat == 0
#guard (((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow (-1.0)).size == 1
#guard (((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow (-1.0)).evalRat ==
  IEEEBinary.toRat (1e-30 : Float)

#guard ((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).size == 2
#guard ((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).evalRat ==
  1 + IEEEBinary.toRat (1e-30 : Float32)
#guard ((AdaptiveFloat.ofFloat (1.5 : Float32)).grow (-1.5)).size == 0
#guard ((AdaptiveFloat.ofFloat (1.5 : Float32)).grow (-1.5)).evalRat == 0
#guard (((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow (-1.0)).size == 1
#guard (((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow (-1.0)).evalRat ==
  IEEEBinary.toRat (1e-30 : Float32)

/-! `sign` -/

#guard (AdaptiveFloat.ofFloat (2.5 : Float)).sign == 1
#guard (AdaptiveFloat.ofFloat (-2.5 : Float)).sign == -1
#guard (AdaptiveFloat.ofFloat (-0.0 : Float)).sign == 0
#guard (AdaptiveFloat.empty : AdaptiveFloat Float).sign == 0
#guard ((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).sign == 1
#guard ((AdaptiveFloat.ofFloat (-1.0 : Float)).grow 1e-30).sign == -1
#guard (((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow (-1.0)).sign == 1
#guard ((((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow (-1.0)).grow (-1e-30)).sign == 0

#guard (AdaptiveFloat.ofFloat (2.5 : Float32)).sign == 1
#guard (AdaptiveFloat.ofFloat (-2.5 : Float32)).sign == -1
#guard (AdaptiveFloat.ofFloat (-0.0 : Float32)).sign == 0
#guard (AdaptiveFloat.empty : AdaptiveFloat Float32).sign == 0
#guard ((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).sign == 1
#guard ((AdaptiveFloat.ofFloat (-1.0 : Float32)).grow 1e-30).sign == -1
#guard (((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow (-1.0)).sign == 1
#guard ((((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow (-1.0)).grow (-1e-30)).sign == 0

/-! `isNonoverlapping` -/

#guard (AdaptiveFloat.empty : AdaptiveFloat Float).isNonoverlapping
#guard (AdaptiveFloat.ofFloat (1.5 : Float)).isNonoverlapping
#guard (⟨Buffer.ofArray #[(0.5 : Float), 1.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard (⟨Buffer.ofArray #[(1e-30 : Float), 1.0, 8.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(1.0 : Float), 3.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(1.0 : Float), 1.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(0.0 : Float), 1.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(0.5 : Float), -0.0, 1.0]⟩ : AdaptiveFloat Float).isNonoverlapping
#guard (((AdaptiveFloat.ofFloat (1.0 : Float)).grow 1e-30).grow 3.0).isNonoverlapping

#guard (AdaptiveFloat.empty : AdaptiveFloat Float32).isNonoverlapping
#guard (AdaptiveFloat.ofFloat (1.5 : Float32)).isNonoverlapping
#guard (⟨Buffer.ofArray #[(0.5 : Float32), 1.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard (⟨Buffer.ofArray #[(1e-30 : Float32), 1.0, 8.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(1.0 : Float32), 3.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(1.0 : Float32), 1.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(0.0 : Float32), 1.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard !(⟨Buffer.ofArray #[(0.5 : Float32), -0.0, 1.0]⟩ : AdaptiveFloat Float32).isNonoverlapping
#guard (((AdaptiveFloat.ofFloat (1.0 : Float32)).grow 1e-30).grow 3.0).isNonoverlapping

end NumLean.Tests.AdaptiveFloat
