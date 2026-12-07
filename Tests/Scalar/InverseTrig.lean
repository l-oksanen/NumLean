/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Util

@[expose] public section

namespace NumLean.Tests.InverseTrig

open NumLean

-- compile-time checks at `ℝ`
noncomputable example : ROps.pi (R := ℝ) = Real.pi := rfl
noncomputable example (x : ℝ) : ROps.acos x = Real.arccos x := rfl
noncomputable example (x : ℝ) : ROps.atan x = Real.arctan x := rfl
noncomputable example (y x : ℝ) : ROps.atan2 y x = realAtan2 y x := rfl
example (y x : ℝ) (hx : 0 < x) : ROps.atan2 y x = Real.arctan (y / x) :=
  realAtan2_of_pos hx
noncomputable example (x : ℝ) : ROps.asin x = Real.arcsin x := rfl

/-- Chebyshev nodes `cos ((2i+1) π / 2n)`, written for a generic scalar. -/
def chebNodes {R : Type} [ROps R] (n : Nat) : Array R :=
  (Array.range n).map fun (i : Nat) =>
    ROps.cos ((2 * (Nat.cast i : R) + 1) * ROps.pi / (2 * (Nat.cast n : R)))

open NumLean.Tests.Util

def closeF (a b : Float) : Bool := Float.abs (a - b) < 1e-12
def closeF32 (a b : Float32) : Bool := Float32.abs (a - b) < 1e-5

def run : IO Unit := do
  let pi : Float := ROps.pi
  check "pi bits" <| pi.toBits == 0x400921FB54442D18
  check "acos 0" <| closeF (ROps.acos (0 : Float)) (pi / 2)
  check "acos 1" <| ROps.acos (1 : Float) == 0
  check "atan 1" <| closeF (ROps.atan (1 : Float)) (pi / 4)
  check "atan2 1 (-1)" <| closeF (ROps.atan2 (1 : Float) (-1)) (3 * pi / 4)
  check "atan2 (-1) (-1)" <| closeF (ROps.atan2 (-1 : Float) (-1)) (-3 * pi / 4)
  check "atan2 0 (-1)" <| ROps.atan2 (0 : Float) (-1) == pi
  check "cos pi" <| closeF (ROps.cos pi) (-1)
  check "asin 0" <| ROps.asin (0 : Float) == 0
  check "asin (-1)" <| closeF (ROps.asin (-1 : Float)) (-pi / 2)
  for t in [-1.2, -0.5, 0.3, 1.0, 1.5] do
    check s!"asin (sin {t})" <| closeF (ROps.asin (ROps.sin (t : Float))) t
  check "asin 1" <| closeF (ROps.asin (1 : Float)) (pi / 2)
  check "asin (1/2)" <| closeF (ROps.asin (0.5 : Float)) (pi / 6)
  let n := 7
  let nodes : Array Float := chebNodes n
  let expected : Array Float := (Array.range n).map fun i =>
    Float.cos ((2 * i.toFloat + 1) * 3.141592653589793 / (2 * n.toFloat))
  check "chebNodes size" <| nodes.size == n
  check "chebNodes Float" <| (nodes.zip expected).all fun (a, b) => closeF a b
  -- Float32
  let pi32 : Float32 := ROps.pi
  check "pi32 bits" <| pi32.toBits == 0x40490FDB
  check "acos32 0" <| closeF32 (ROps.acos (0 : Float32)) (pi32 / 2)
  check "acos32 1" <| ROps.acos (1 : Float32) == 0
  check "atan32 1" <| closeF32 (ROps.atan (1 : Float32)) (pi32 / 4)
  check "atan2_32 1 (-1)" <| closeF32 (ROps.atan2 (1 : Float32) (-1)) (3 * pi32 / 4)
  check "atan2_32 (-1) (-1)" <| closeF32 (ROps.atan2 (-1 : Float32) (-1)) (-3 * pi32 / 4)
  check "atan2_32 0 (-1)" <| ROps.atan2 (0 : Float32) (-1) == pi32
  check "asin32 0" <| ROps.asin (0 : Float32) == 0
  check "asin32 1" <| closeF32 (ROps.asin (1 : Float32)) (pi32 / 2)
  check "asin32 (1/2)" <| closeF32 (ROps.asin (0.5 : Float32)) (pi32 / 6)
  check "asin32 (-1)" <| closeF32 (ROps.asin (-1 : Float32)) (-pi32 / 2)
  for t in [-1.2, -0.5, 0.3, 1.0, 1.5] do
    check s!"asin32 (sin {t})" <| closeF32 (ROps.asin (ROps.sin (t : Float32))) t
  check "cos pi32" <| closeF32 (ROps.cos pi32) (-1)

end NumLean.Tests.InverseTrig
