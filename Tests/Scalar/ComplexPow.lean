/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Util

@[expose] public section

/-!
# Complex powers `z ^ n` and `z ^ k` at `Complex64` and `Complex32`

The `NatPow` and `Pow _ Int` instances use Mathlib's `npowBinRec` (repeated squaring) and
`zpowRec npowBinRec`. On exactly representable values (powers of `1 + i`, whose products and
quotients below are exact) they agree with repeated multiplication, and `z ^ 0 = 1`.
-/

namespace NumLean.Tests.ComplexPow

open NumLean

/-- Repeated multiplication, the reference. -/
def powRef {C : Type} [One C] [Mul C] (z : C) : Nat → C
  | 0 => 1
  | n + 1 => powRef z n * z

def z64 : Complex64 := ⟨1, 1⟩
def z32 : Complex32 := ⟨1, 1⟩

/-- `z ^ n` and `z ^ (-n)` agree with repeated multiplication for `n ≤ 12`. -/
def all64 : Bool :=
  (List.range 13).all fun n =>
    z64 ^ n == powRef z64 n && z64 ^ (-(n : Int)) == (powRef z64 n)⁻¹ && z64 ^ (n : Int) == powRef z64 n

def all32 : Bool :=
  (List.range 13).all fun n =>
    z32 ^ n == powRef z32 n && z32 ^ (-(n : Int)) == (powRef z32 n)⁻¹ && z32 ^ (n : Int) == powRef z32 n

open NumLean.Tests.Util

def run : IO Unit := do
  check "Complex64 z ^ n, z ^ (-n) against repeated multiplication" all64
  check "Complex32 z ^ n, z ^ (-n) against repeated multiplication" all32
  check "Complex64 z ^ 0 = 1" (z64 ^ 0 == 1 && z64 ^ (0 : Int) == 1)
  check "Complex32 z ^ 0 = 1" (z32 ^ 0 == 1 && z32 ^ (0 : Int) == 1)
  -- `(1 + i) ^ 2 = 2i`, `(1 + i) ^ 4 = -4`, `(1 + i) ^ (-2) = -i / 2`
  check "Complex64 (1 + i) powers"
    (z64 ^ 2 == ⟨0, 2⟩ && z64 ^ 4 == ⟨-4, 0⟩ && z64 ^ (-2 : Int) == ⟨0, -0.5⟩)
  check "Complex32 (1 + i) powers"
    (z32 ^ 2 == ⟨0, 2⟩ && z32 ^ 4 == ⟨-4, 0⟩ && z32 ^ (-2 : Int) == ⟨0, -0.5⟩)
  -- a base off the unit circle: `(2 + i) ^ 3 = 2 + 11 i`
  check "Complex64 (2 + i) ^ 3" ((⟨2, 1⟩ : Complex64) ^ 3 == ⟨2, 11⟩)
  check "Complex32 (2 + i) ^ 3" ((⟨2, 1⟩ : Complex32) ^ 3 == ⟨2, 11⟩)

end NumLean.Tests.ComplexPow
