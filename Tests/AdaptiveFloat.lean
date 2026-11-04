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
`-0.0`; its exact value, read through `evalRat`, is the value of `a`. At `Float` and `Float32`.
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

end NumLean.Tests.AdaptiveFloat
