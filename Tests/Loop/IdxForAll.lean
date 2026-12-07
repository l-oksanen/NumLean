/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
`for_all (i : Idx64 lo hi) in lo...hi` and `for_all_fast`, and the `Idx32` forms (`NumLean/Loop/Range/Idx.lean`):
sums over signed and literal ranges, with one and two mutable variables; the stencils as loops, whose
bodies have no proof term (the bounds come from `idx_bounds`, with the size hypothesis of the signature and the
fits proof `hfits` of the loop); the loop rejected without a size hypothesis; and agreement with the same loops
over `Fin` at small sizes.
-/

set_option backward.do.legacy false

namespace NumLean.Tests.IdxForAll

open NumLean

/-! ### Sums -/

def sumIdx64 : Int := Id.run do
  let mut acc : Int := 0
  for_all (i : Idx64 0 10) in 0...10 do
    acc := acc + i.val.toInt
  return acc

def sumIdx64Fast : Int := Id.run do
  let mut acc : Int := 0
  for_all_fast (i : Idx64 0 10) in 0...10 do
    acc := acc + i.val.toInt
  return acc

#guard sumIdx64 = 45
#guard sumIdx64Fast = 45

/-- A signed range, and the membership proof named `hmem`. -/
def sumSigned : Int := Id.run do
  let mut acc : Int := 0
  for_all hmem : (i : Idx64 (-3) 4) in (-3)...4 do
    have _h := hmem
    acc := acc + 10 * i.val.toInt + 1
  return acc

def sumSignedFast : Int := Id.run do
  let mut acc : Int := 0
  for_all_fast (i : Idx64 (-3) 4) in (-3)...4 do
    acc := acc + 10 * i.val.toInt + 1
  return acc

#guard sumSigned = 7
#guard sumSignedFast = 7

/-- `Idx32` ranges. -/
def sumIdx32 : Int := Id.run do
  let mut acc : Int := 0
  for_all (i : Idx32 (-2) 5) in (-2)...5 do
    acc := acc + i.val.toInt
  return acc

def sumIdx32Fast : Int := Id.run do
  let mut acc : Int := 0
  for_all_fast (i : Idx32 (-2) 5) in (-2)...5 do
    acc := acc + i.val.toInt
  return acc

#guard sumIdx32 = 7
#guard sumIdx32Fast = 7

/-- Two mutable variables. -/
def sumCount (n : Nat) (hn : n < 2^63) : Int × Nat := Id.run do
  let mut acc : Int := 0
  let mut count : Nat := 0
  for_all (i : Idx64 0 n) in 0...n do
    acc := acc + i.val.toInt
    count := count + 1
  return (acc, count)

def sumCountFast (n : Nat) (hn : n < 2^31) : Int × Nat := Id.run do
  let mut acc : Int := 0
  let mut count : Nat := 0
  for_all_fast (i : Idx32 0 n) in 0...n do
    acc := acc + i.val.toInt
    count := count + 1
  return (acc, count)

#guard sumCount 10 (by decide) = (45, 10)
#guard sumCountFast 10 (by decide) = (45, 10)

/-- An empty range and a reversed one: `hi ≤ lo` runs no iteration. -/
def countRange (lo hi : Int) (h : -2^63 ≤ lo ∧ hi < 2^63) : Nat := Id.run do
  let mut count : Nat := 0
  for_all (_i : Idx64 lo hi) in lo...hi do
    count := count + 1
  return count

#guard countRange 3 3 (by decide) = 0
#guard countRange 5 2 (by decide) = 0
#guard countRange (-2) 2 (by decide) = 4

/-! ### Stencils

The bodies are those of `Tests/Index/RawIndex.lean`, with no proof term. -/

section Stencils

/-- The three-point stencil from a tensor with ghost cells. -/
def stencil (n : Nat) (hn : n < 2^63) (x : Float^[Idx (-1) (n + 1)]) : Float^[n] := Id.run do
  let mut y : Float^[n] := Tensor.replicate 0
  for_all (i : Idx64 0 n) in 0...n do
    y := setElem y i (x[i - 1] - 2 * x[i] + x[i + 1])
  return y

/-- The forward stencil on a tensor over `Fin (n + 2)`. -/
def forward (n : Nat) (hn : n + 2 < 2^63) (x : Float^[n + 2]) : Float^[n] := Id.run do
  let mut y : Float^[n] := Tensor.replicate 0
  for_all (i : Idx64 0 n) in 0...n do
    y := setElem y i (x[i] - 2 * x[i + 1] + x[i + 2])
  return y

/-- The same with `for_all_fast`. -/
def forwardFast (n : Nat) (hn : n + 2 < 2^63) (x : Float^[n + 2]) : Float^[n] := Id.run do
  let mut y : Float^[n] := Tensor.replicate 0
  for_all_fast (i : Idx64 0 n) in 0...n do
    y := setElem y i (x[i] - 2 * x[i + 1] + x[i + 2])
  return y

/-- The reverse read. -/
def reverse (n : Nat) (hn : n < 2^63) (x : Float^[n]) : Float^[n] := Id.run do
  let mut y : Float^[n] := Tensor.replicate 0
  for_all (i : Idx64 0 n) in 0...n do
    y := setElem y i x[n.toInt64 - 1 - i]
  return y

/-- A literal extent: no hypothesis. -/
def sumLiteral (x : Float^[8]) : Float := Id.run do
  let mut s : Float := 0
  for_all (i : Idx64 0 7) in 0...7 do
    s := s + x[i] * x[i + 1]
  return s

/-- The five-point stencil on the interior of a grid, with nested loops. -/
def fivePoint (m n : Nat) (hm : m + 2 < 2^63) (hn : n + 2 < 2^63) (A : Float^[m + 2, n + 2]) :
    Float^[m + 2, n + 2] := Id.run do
  let mut B : Float^[m + 2, n + 2] := Tensor.replicate 0
  for_all (i : Idx64 1 (m + 1)) in 1...(m + 1) do
    for_all (j : Idx64 1 (n + 1)) in 1...(n + 1) do
      B := setElem B (i, j) (A[i - 1, j] + A[i + 1, j] + A[i, j - 1] + A[i, j + 1] - 4 * A[i, j])
  return B

/-- `hfits` is in the body's context. -/
def hfitsVisible (n : Nat) (hn : n < 2^63) : Nat := Id.run do
  let mut c : Nat := 0
  for_all (_i : Idx64 0 n) in 0...n do
    have _h : (n : Int) < 2^63 := hfits.2
    c := c + 1
  return c

#guard hfitsVisible 5 (by decide) = 5

/-- The same at `Idx32`. -/
def forward32 (n : Nat) (hn : n + 2 < 2^31) (x : Float^[n + 2]) : Float^[n] := Id.run do
  let mut y : Float^[n] := Tensor.replicate 0
  for_all (i : Idx32 0 n) in 0...n do
    y := setElem y i (x[i] - 2 * x[i + 1] + x[i + 2])
  return y

-- Without a size hypothesis, the fits proof fails: the loop is rejected. The variables are unused because the
-- failing elaboration is discarded.
set_option linter.unusedVariables false in
example (n : Nat) (x : Float^[n]) : True := by
  fail_if_success
    have : Float := Id.run do
      let mut s : Float := 0
      for_all (i : Idx64 0 n) in 0...n do
        s := s + x[i]
      return s
  trivial

-- The same at `Idx32`, with only a bound `n < 2^63`.
set_option linter.unusedVariables false in
example (n : Nat) (hn : n < 2^63) (x : Float^[n]) : True := by
  fail_if_success
    have : Float := Id.run do
      let mut s : Float := 0
      for_all (i : Idx32 0 n) in 0...n do
        s := s + x[i]
      return s
  trivial

end Stencils

/-! ### Agreement with the loops over `Fin` -/

section Agreement

/-- The three-point stencil over `Fin n`, through raw `Int` reads. -/
def stencilFin (n : Nat) (x : Float^[Idx (-1) (n + 1)]) : Float^[n] := Id.run do
  let mut y : Float^[n] := Tensor.replicate 0
  for_all (k : Fin n) in 0...n do
    y := setElem y k (x[(k : Int) - 1] - 2 * x[(k : Int)] + x[(k : Int) + 1])
  return y

def forwardFin (n : Nat) (x : Float^[n + 2]) : Float^[n] := Id.run do
  let mut y : Float^[n] := Tensor.replicate 0
  for_all (k : Fin n) in 0...n do
    y := setElem y k (x[k.val] - 2 * x[k.val + 1] + x[k.val + 2])
  return y

def reverseFin (n : Nat) (x : Float^[n]) : Float^[n] := Id.run do
  let mut y : Float^[n] := Tensor.replicate 0
  for_all (k : Fin n) in 0...n do
    y := setElem y k x[n - 1 - k.val]
  return y

def fivePointFin (m n : Nat) (A : Float^[m + 2, n + 2]) : Float^[m + 2, n + 2] := Id.run do
  let mut B : Float^[m + 2, n + 2] := Tensor.replicate 0
  for_all (i : Fin m) in 0...m do
    for_all (j : Fin n) in 0...n do
      B := setElem B (i.val + 1, j.val + 1)
        (A[i.val, j.val + 1] + A[i.val + 2, j.val + 1] + A[i.val + 1, j.val] + A[i.val + 1, j.val + 2] -
          4 * A[i.val + 1, j.val + 1])
  return B

/-- The entries of two tensors over `Fin n` are equal, bit for bit. -/
def sameVec {n : Nat} (x y : Float^[n]) : Bool :=
  (List.finRange n).all fun k => x[k].toBits == y[k].toBits

def sameMat {m n : Nat} (x y : Float^[m, n]) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => x[i, j].toBits == y[i, j].toBits

def ghost : Float^[Idx (-1) 6] := Tensor.ofFn fun k => ((k : Int) * (k : Int)).toNat.toFloat + 0.25 * (k : Int).natAbs.toFloat
def vec7 : Float^[7] := ⊞[1.5, -2.0, 0.25, 8.0, 3.0, -1.0, 0.5]
def grid : Float^[5, 6] := Tensor.ofFn fun (i, j) => (i.val * 7 + j.val * j.val).toFloat * 0.5

#guard sameVec (stencil 5 (by decide) ghost) (stencilFin 5 ghost)
#guard sameVec (forward 5 (by decide) vec7) (forwardFin 5 vec7)
#guard sameVec (forwardFast 5 (by decide) vec7) (forwardFin 5 vec7)
#guard sameVec (forward32 5 (by decide) vec7) (forwardFin 5 vec7)
#guard sameVec (reverse 7 (by decide) vec7) (reverseFin 7 vec7)
#guard sameMat (fivePoint 3 4 (by decide) (by decide) grid) (fivePointFin 3 4 grid)
#guard sumLiteral (⊞[1.0, 2, 3, 4, 5, 6, 7, 8]) = 1 * 2 + 2 * 3 + 3 * 4 + 4 * 5 + 5 * 6 + 6 * 7 + 7 * 8

end Agreement

/-! ### Form 2: `for_all (i : Idx lo hi)`, one run-time check

The body is written once and runs at `Idx64` when the range fits `Int64`, at `Idx` (over `Int`) otherwise. No
size hypothesis and no proof term. -/

section Form2

/-- The three-point stencil, with no size hypothesis. -/
def stencilIdx (n : Nat) (x : Float^[Idx (-1) (n + 1)]) : Float^[n] := Id.run do
  let mut y : Float^[n] := Tensor.replicate 0
  for_all (i : Idx 0 n) in 0...n do
    y := setElem y i (x[i - 1] - 2 * x[i] + x[i + 1])
  return y

/-- A read-only reduction on `Float^[n]`. -/
def sumSq (n : Nat) (x : Float^[n]) : Float := Id.run do
  let mut s : Float := 0
  for_all (i : Idx 0 n) in 0...n do
    s := s + x[i] * x[i]
  return s

/-- The same in form 1, and over `Fin`. -/
def sumSqIdx64 (n : Nat) (hn : n < 2^63) (x : Float^[n]) : Float := Id.run do
  let mut s : Float := 0
  for_all (i : Idx64 0 n) in 0...n do
    s := s + x[i] * x[i]
  return s

def sumSqFin (n : Nat) (x : Float^[n]) : Float := Id.run do
  let mut s : Float := 0
  for_all (k : Fin n) in 0...n do
    s := s + x[k] * x[k]
  return s

/-- `for_all_fast` with two mutable variables, and a read at `i + k` with `k : Nat`. The read is past the end
of the range, so the machine branch needs the hypothesis `hk` (`i + k` wraps for large `k`); the `Int` branch
needs none. -/
def sumShiftCount (n k : Nat) (hk : n + k < 2^63) (x : Float^[Idx 0 (n + k)]) : Float × Nat := Id.run do
  let mut s : Float := 0
  let mut count : Nat := 0
  for_all_fast (i : Idx 0 n) in 0...n do
    s := s + x[i + k]
    count := count + 1
  return (s, count)

def sumShiftCountFin (n k : Nat) (x : Float^[Idx 0 (n + k)]) : Float × Nat := Id.run do
  let mut s : Float := 0
  let mut count : Nat := 0
  for_all_fast (j : Fin n) in 0...n do
    s := s + x[((j.val + k : Nat) : Int)]
    count := count + 1
  return (s, count)

def shifted : Float^[Idx 0 9] := Tensor.ofFn fun k => (k : Int).toNat.toFloat * 1.5 - 2

#guard sameVec (stencilIdx 5 ghost) (stencil 5 (by decide) ghost)
#guard sameVec (stencilIdx 5 ghost) (stencilFin 5 ghost)
#guard (sumSq 7 vec7).toBits == (sumSqIdx64 7 (by decide) vec7).toBits
#guard (sumSq 7 vec7).toBits == (sumSqFin 7 vec7).toBits
#guard sumShiftCount 6 3 (by decide) shifted == sumShiftCountFin 6 3 shifted
#guard (sumShiftCount 6 3 (by decide) shifted).2 == 6
#guard sumSq 0 (Tensor.replicate 0) == 0

/-- A range that does not fit `Int64`: the loop runs over `Int` at run time (the body also elaborates at
`Idx64 (2^63) (2^63 + 3)`, a type with no value). The entries are `1, 2, 3`. -/
def big : Float^[Idx (2^63) (2^63 + 3)] := Tensor.ofFn fun k => ((k : Int) - 2^63).toNat.toFloat + 1

def sumBig : Float × Nat := Id.run do
  let mut s : Float := 0
  let mut count : Nat := 0
  for_all (i : Idx (2^63) (2^63 + 3)) in (2^63)...(2^63 + 3) do
    s := s + big[i]
    count := count + 1
  return (s, count)

#guard sumBig = (6, 3)

-- A body that elaborates at `Idx` but not at `Idx64`: `n.toInt64 - 1 - i` needs `i : Int64`. It is a form-1
-- body. The variables are unused because the failing elaboration is discarded.
set_option linter.unusedVariables false in
example (n : Nat) (x : Float^[n]) : True := by
  fail_if_success
    have : Float := Id.run do
      let mut s : Float := 0
      for_all (i : Idx 0 n) in 0...n do
        s := s + x[n.toInt64 - 1 - i]
      return s
  trivial

-- A named membership proof is rejected.
set_option linter.unusedVariables false in
example (n : Nat) (x : Float^[n]) : True := by
  fail_if_success
    have : Float := Id.run do
      let mut s : Float := 0
      for_all h : (i : Idx 0 n) in 0...n do
        s := s + x[i]
      return s
  trivial

end Form2

end NumLean.Tests.IdxForAll
