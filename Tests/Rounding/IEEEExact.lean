/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Exact
public import NumLean.Rounding.Instances
public meta import NumLean.Rounding.Internal.IEEE.Exact
public meta import NumLean.Rounding.Instances

/-!
# Tests of `NumLean.Rounding.Internal.IEEE.Exact`

The constant `IEEEBinary.twoPow F k` is the float `2^k` for `TwoPowInRange F k` (from the smallest
subnormal to the largest power of two), built from its bit pattern. These tests pin it to the bits
of `2^k` in both formats at the ends of the range, and run `scaleB`, whose exactness is
`IEEEBinary.toReal_scaleB`.
-/

@[expose] public section

namespace NumLean.Tests.IEEEExact

open NumLean

-- `twoPow Float k` is the float `2^k`, bit for bit: subnormals `2^k` for `-1074 ≤ k ≤ -1023`,
-- normals with biased exponent `k + 1023` up to `2^1023`.
#guard (IEEEBinary.twoPow Float (-1074)).toBits == 0x0000000000000001
#guard (IEEEBinary.twoPow Float (-1073)).toBits == 0x0000000000000002
#guard (IEEEBinary.twoPow Float (-1023)).toBits == 0x0008000000000000
#guard (IEEEBinary.twoPow Float (-1022)).toBits == 0x0010000000000000
#guard (IEEEBinary.twoPow Float (-1)).toBits == 0x3FE0000000000000
#guard (IEEEBinary.twoPow Float 0).toBits == 0x3FF0000000000000
#guard (IEEEBinary.twoPow Float 1).toBits == 0x4000000000000000
#guard (IEEEBinary.twoPow Float 63).toBits == 0x43E0000000000000
#guard (IEEEBinary.twoPow Float 1023).toBits == 0x7FE0000000000000

#guard (IEEEBinary.twoPow Float32 (-149)).toBits == 0x00000001
#guard (IEEEBinary.twoPow Float32 (-127)).toBits == 0x00400000
#guard (IEEEBinary.twoPow Float32 (-126)).toBits == 0x00800000
#guard (IEEEBinary.twoPow Float32 0).toBits == 0x3F800000
#guard (IEEEBinary.twoPow Float32 63).toBits == 0x5F000000
#guard (IEEEBinary.twoPow Float32 127).toBits == 0x7F000000

#guard IEEEBinary.scaleB (1.5 : Float) 10 == 1536.0
#guard IEEEBinary.scaleB (1.5 : Float) (-10) == 1.5 / 1024.0
#guard IEEEBinary.scaleB (-3.0 : Float) 0 == -3.0
#guard IEEEBinary.scaleB (1.0 : Float) (-1074) == 4.9406564584124654e-324
#guard IEEEBinary.scaleB (1.5 : Float32) 10 == 1536.0

/-- The range of `twoPow` is the exponents `emin … maxExponent + p - 1`. -/
example : IEEEBinary.TwoPowInRange Float (-1074) ∧ IEEEBinary.TwoPowInRange Float 1023 ∧
    ¬ IEEEBinary.TwoPowInRange Float 1024 ∧ ¬ IEEEBinary.TwoPowInRange Float (-1075) := by
  unfold IEEEBinary.TwoPowInRange IEEEBinary.emin IEEEBinary.precision
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

end NumLean.Tests.IEEEExact
