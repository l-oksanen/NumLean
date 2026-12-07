/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import Tests.Storage.IndexArrayRun
public import Tests.Storage.IndexArrayPredicatesRun

@[expose] public section

/-! Run-time tests of `IndexArray.findSorted`: the dispatching bisection kernel against a linear
search on `toList` for sorted arrays, and against `Internal.findSortedFn` evaluated directly for
unsorted ones, on the three storages, for present and absent values (also at or above `2 ^ 32` and
`2 ^ 64`) and for ranges that are empty, reversed, a sub-range or beyond the array. -/

namespace NumLean.Tests.IndexArraySearch

open NumLean.Tests.IndexArray

/-- The bounds of the arrays, one per storage. -/
def inputBounds : List Nat := [2 ^ 31, 2 ^ 40, 2 ^ 70]

/-- Strictly increasing entries below `bound` (`n ≤ 300 ≪ bound`), with gaps: the entry `i` is
`bound - 8 n + 8 i` plus a pseudo-random number below `4`. -/
def sortedEntry (n bound seed i : Nat) : Nat :=
  (bound - 8 * n + 8 * i + prng (seed + i) % 4) % bound

/-- The values to look for: the entries at a few positions, with their neighbours, and the values
around the thresholds of the storages. -/
def probes (l : List Nat) (bound : Nat) (all : Bool) : List Nat :=
  let n := l.length
  let positions := if all then List.range n else [0, 1, 2, n / 2, n - 2, n - 1].eraseDups
  let around := positions.flatMap fun k => [l[k]! - 1, l[k]!, l[k]! + 1]
  around ++ [0, 1, 2, bound - 1, bound, bound + 1, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32,
    2 ^ 32 + 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 70]

/-- The ends of the ranges: empty, reversed, a sub-range, at the end, beyond the array. -/
def ends (n : Nat) : List Nat := [0, 1, 2, n / 2, n - 1, n, n + 1, n + 3, 2 ^ 40, 2 ^ 70]

/-- The model on a sorted array: the first position `start ≤ k < stop` below the size whose entry
is `v`. -/
def linearModel (a : Array Nat) (start stop v : Nat) : Option Nat := Id.run do
  for k in [start:min stop a.size] do
    if a[k]! == v then return some k
  return none

/-- A sorted array against the linear search, on every range and value. -/
def checkSorted (n bound seed : Nat) (hb : 0 < bound) : IO Unit := do
  let x := IndexArray.ofFn (n := n) bound (fun i => sortedEntry n bound seed i.1)
    (fun _ => Nat.mod_lt _ hb)
  let w := width x
  check (w == expectedWidth bound) s!"findSorted input width {w}"
  let a := x.toList.toArray
  for v in probes x.toList bound (n ≤ 2) do
    for start in ends n do
      for stop in ends n do
        let got := (x.findSorted start stop v).map (·.1)
        check (got == linearModel a start stop v)
          s!"findSorted {start} {stop} {v} (n = {n}, width {w}): {got}"

/-- An array that is not sorted against `Internal.findSortedFn`, evaluated directly: the kernel
follows the same probes, so it returns the same position. -/
def checkUnsorted (n bound variant seed : Nat) (hb : 0 < bound) : IO Unit := do
  let x := IndexArray.ofFn (n := n) bound
    (fun i => Tests.IndexArrayPredicates.raw variant n bound seed i.1 % bound) (fun _ => Nat.mod_lt _ hb)
  let w := width x
  check (w == expectedWidth bound) s!"findSorted input width {w}"
  for v in probes x.toList bound (n ≤ 2) do
    for start in ends n do
      for stop in ends n do
        let got := x.findSorted start stop v
        let want := IndexArray.Internal.findSortedFn n start stop (fun i => x[i]) v
        check (got == want)
          s!"findSorted {start} {stop} {v} (n = {n}, variant {variant}, width {w}): {got}, {want}"

def run : IO Unit := do
  for n in [0, 1, 2, 300] do
    for bound in inputBounds do
      if hb : 0 < bound then
        checkSorted n bound (n + 5) hb
        for variant in [0, 1, 2, 3, 4] do
          checkUnsorted n bound variant (n + 11) hb
      else throw (IO.userError "bound")

end NumLean.Tests.IndexArraySearch
