/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Float64

/-!
# Lemmas on the powers of `Float64`

Tier 2. A power with a literal exponent `n ≤ 3` is the product it computes (`Float64.powNat`, in
`NumLean/Scalar/Float64.lean`): `x ^ 2 = x * x`, `x ^ 3 = x * x * x`, `x ^ 1 = x`, `x ^ 0 = 1`, by definition. A
proof about the rounding of `x ^ 2` rewrites it to the product, whose rounding law it has.
-/

@[expose] public section

namespace NumLean.Float64.Lemmas

theorem pow_zero (x : Float64) : x ^ 0 = 1 := rfl

theorem pow_one (x : Float64) : x ^ 1 = x := rfl

theorem pow_two (x : Float64) : x ^ 2 = x * x := rfl

theorem pow_three (x : Float64) : x ^ 3 = x * x * x := rfl

end NumLean.Float64.Lemmas
