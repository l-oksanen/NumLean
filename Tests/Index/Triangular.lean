/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

open NumLean.TriangularIndex.Lemmas
/-!
# Triangular index types

`TriangularIndex n k part order` and `UpperHessenbergIndex n` against brute force (`run`, called by
the test driver), for every `n < 9`, `k < 11`, part and order: walking the entries row by row
(`rowMajor`) or column by column (`colMajor`) visits the flat indices `0, 1, 2, …` in turn, `fromFin`
inverts `toFin`, the machine-word `toUSize` and `sizeUSize` equal `toFin` and the size, and the size is
the number of entries. The packed strict lower triangle of GradBench's GMM
(`c * (2 * d - c - 1) / 2 + (r - c - 1)` for the entry in row `r`, column `c`) is
`TriangularIndex d 1 .lower .colMajor`, and column `j` of `UpperHessenbergIndex n` starts at
`j * (j + 3) / 2`.
-/

namespace NumLean.Tests.Triangular

open NumLean TriangularIndex

/-- The flat order of `TriangularIndex n k part order` is the walk in `order`. -/
def check (n k : Nat) (part : Part) (order : Order) : Bool := Id.run do
  let mut f := 0
  let mut ok := true
  for a in List.range n do
    for b in List.range n do
      let (i, j) := if order == .rowMajor then (a, b) else (b, a)
      if h : i < n ∧ j < n ∧ part.Holds k i j then
        let x : TriangularIndex n k part order := ⟨⟨i, h.1⟩, ⟨j, h.2.1⟩, h.2.2⟩
        ok := ok && (toFin x).1 == f && IndexType.toUSize x == f.toUSize &&
          fromFin (toFin x) == x
        f := f + 1
  return ok && f == size n k &&
    IndexType.sizeUSize (TriangularIndex n k part order) == f.toUSize

/-- Every `n < 9`, `k < 11`, part and order. -/
def checkAll : Bool :=
  (List.range 9).all fun n => (List.range 11).all fun k =>
    [Part.upper, .lower].all fun part => [Order.rowMajor, .colMajor].all fun order =>
      check n k part order

/-- GradBench's packed strict lower triangle, column by column. -/
def checkGmm (d : Nat) : Bool := Id.run do
  let mut ok := true
  for r in List.range d do
    for c in List.range d do
      if h : r < d ∧ c < d ∧ c + 1 ≤ r then
        let x : TriangularIndex d 1 .lower .colMajor := ⟨⟨r, h.1⟩, ⟨c, h.2.1⟩, h.2.2⟩
        ok := ok && (toFin x).1 == c * (2 * d - c - 1) / 2 + (r - c - 1)
  return ok

/-- Arnoldi's Hessenberg matrix: the walk column by column is the flat order, and column `j` starts
at `j * (j + 3) / 2`. -/
def checkHessenberg (n : Nat) : Bool := Id.run do
  let mut f := 0
  let mut ok := true
  for j in List.range n do
    ok := ok && f == j * (j + 3) / 2
    for i in List.range (n + 1) do
      if h : i < n + 1 ∧ j < n ∧ i ≤ j + 1 then
        let x : UpperHessenbergIndex n := ⟨⟨i, h.1⟩, ⟨j, h.2.1⟩, h.2.2⟩
        ok := ok && (toFin x).1 == f && IndexType.toUSize x == f.toUSize &&
          fromFin (toFin x) == x
        f := f + 1
  return ok && f == UpperHessenbergIndex.size n &&
    IndexType.sizeUSize (UpperHessenbergIndex n) == f.toUSize

/-- Reads at raw pairs. -/
def lower4 : Float^[LowerTriangularIndex 4] := Tensor.ofFn fun x => (10 * x.i.1 + x.j.1).toFloat

def upperCol4 : Float^[TriangularIndex 4 0 .upper .colMajor] :=
  Tensor.ofFn fun x => (10 * x.i.1 + x.j.1).toFloat

def hess3 : Float^[UpperHessenbergIndex 3] := Tensor.ofFn fun x => (10 * x.i.1 + x.j.1).toFloat

def run : IO Unit := do
  unless checkAll do
    throw <| IO.userError "triangular index order, inverse or machine words failed"
  unless (List.range 20).all checkGmm do
    throw <| IO.userError "TriangularIndex d 1 .lower .colMajor is not GradBench's GMM packing"
  unless (List.range 12).all checkHessenberg do
    throw <| IO.userError "UpperHessenbergIndex order, inverse or machine words failed"
  unless lower4[(3, 1)] == 31 && lower4[(2, 2)] == 22 && upperCol4[(1, 3)] == 13 &&
      hess3[(3, 2)] == 32 && hess3[(0, 0)] == 0 do
    throw <| IO.userError "read of a triangular tensor at a raw pair failed"

example (n : Nat) : size n = n * (n + 1) / 2 := size_zero n

example : size 5 1 = 10 := by decide

example : UpperHessenbergIndex.size 4 = 14 := by decide

/-- The defaults: `k = 0`, `upper`, row-major. -/
example : TriangularIndex 4 = UpperTriangularIndex 4 0 := rfl

end NumLean.Tests.Triangular
