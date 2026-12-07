/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import Tests.Storage.IndexArrayRun

@[expose] public section

/-! Run-time tests of `IndexArray.isBounded` and `IndexArray.isSorted` (and the `Decidable` instances
that name them): the kernels against models computed on `toList`, for the three storages, sorted,
unsorted and equal-neighbour arrays, and ranges that are empty, reversed or beyond the array. -/

namespace NumLean.Tests.IndexArrayPredicates

open NumLean.Tests.IndexArray

/-- The entries of the variant `v` below `bound` (`0 < bound`): `0` increasing up to `bound - 1`,
`1` with an equal neighbour, `2` with a dip, `3` pseudo-random, `4` constant. -/
def raw (v n bound seed i : Nat) : Nat :=
  let ramp := bound - n + i
  match v with
  | 0 => ramp
  | 1 => if i = 5 then ramp - 1 else ramp
  | 2 => if i = 7 then 0 else ramp
  | 3 => prng (seed + i) / 2 ^ 9
  | _ => bound - 1

/-- The model of `Bounded`. -/
def boundedModel (l : List Nat) (m : Nat) : Bool := l.all (· < m)

/-- The model of `Sorted`: the entries at the positions `start ≤ k < stop` are pairwise increasing. -/
def sortedModel (l : List Nat) (start stop : Nat) : Bool :=
  decide (((l.take stop).drop start).Pairwise (· < ·))

def checkPredicates (n bound v seed : Nat) (hb : 0 < bound) : IO Unit := do
  let x := IndexArray.ofFn (n := n) bound (fun i => raw v n bound seed i % bound)
    (fun _ => Nat.mod_lt _ hb)
  let l := x.toList
  let w := width x
  let big := l.foldl max 0
  for m in [0, 1, 2, big, big + 1, bound - 1, bound, bound + 1, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1,
      2 ^ 32, 2 ^ 32 + 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70] do
    check (x.isBounded m == boundedModel l m) s!"isBounded {m} (n = {n}, bound {bound}, v {v}, width {w})"
    check (decide (x.Bounded m) == boundedModel l m) s!"decide Bounded {m} (width {w})"
  for start in [0, 1, 4, 5, 6, 7, 8, n, n + 3, 2 ^ 70] do
    for stop in [0, 1, 5, 6, 8, 9, n, n + 3, 2 ^ 70] do
      check (x.isSorted start stop == sortedModel l start stop)
        s!"isSorted {start} {stop} (n = {n}, bound {bound}, v {v}, width {w})"
      check (decide (x.Sorted start stop) == sortedModel l start stop)
        s!"decide Sorted {start} {stop} (width {w})"

/-- The pointers of variant `v` of `k` entries with the step `sc`: `0` valid ramp, `1` first entry
nonzero, `2` a decrease, `3` constant `0`. -/
def pointer (v sc i : Nat) : Nat :=
  match v with
  | 0 => i * sc
  | 1 => if i = 0 then 1 else i * sc
  | 2 => if i = 3 then 2 * sc - 1 else i * sc
  | _ => 0

/-- The model of `OffsetsValid`. -/
def offsetsModel (l : List Nat) (nValues : Nat) : Bool :=
  !l.isEmpty && l.head? == some 0 && (l.zip l.tail).all (fun (a, b) => decide (a ≤ b)) &&
    l.all (· ≤ nValues)

def checkOffsets (k v sc : Nat) : IO Unit := do
  let bound := (k + 1) * sc + 2
  if hb : 0 < bound then
    let x := IndexArray.ofFn (n := k) bound (fun i => pointer v sc i.1 % bound)
      (fun _ => Nat.mod_lt _ hb)
    let l := x.toList
    let w := width x
    for nValues in [0, 1, (k - 1) * sc - 1, (k - 1) * sc, (k - 1) * sc + 1, k * sc, 2 ^ 31, 2 ^ 32,
        2 ^ 63, 2 ^ 64, 2 ^ 70] do
      check (x.isOffsetsValid nValues == offsetsModel l nValues)
        s!"isOffsetsValid {nValues} (k = {k}, v {v}, step {sc}, width {w}, entries {l.take 6})"
      check (decide (x.OffsetsValid nValues) == offsetsModel l nValues)
        s!"decide OffsetsValid {nValues} (k = {k}, v {v}, step {sc}, width {w})"
  else throw (IO.userError "bound")

def run : IO Unit := do
  for k in [0, 1, 2, 4, 5, 300] do
    for sc in [1, 2 ^ 20, 2 ^ 25, 2 ^ 40, 2 ^ 64] do
      for v in [0, 1, 2, 3] do
        checkOffsets k v sc
  check ((IndexArray.ofArray #[0, 2, 2, 5]).isOffsetsValid 5) "ofArray valid pointers"
  check (!(IndexArray.ofArray #[0, 2, 2, 5]).isOffsetsValid 4) "pointer above nValues"
  check (!(IndexArray.ofArray #[0, 3, 2, 5]).isOffsetsValid 5) "decreasing pointers"
  check (!(IndexArray.ofArray #[1, 3, 4, 5]).isOffsetsValid 5) "first pointer nonzero"
  check (!(IndexArray.ofArray #[]).isOffsetsValid 5) "no pointers"
  check ((IndexArray.ofArray #[0]).isOffsetsValid 0) "one pointer"
  for n in [0, 1, 2, 300] do
    for bound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
      for v in [0, 1, 2, 3, 4] do
        if hb : 0 < bound then checkPredicates n bound v (n + v) hb
        else throw (IO.userError "bound")
  -- a sorted array is accepted, the dip and the equal neighbour are found
  let x := IndexArray.ofArray #[1, 3, 4, 9]
  check (x.isSorted 0 4) "sorted ofArray"
  check (!(IndexArray.ofArray #[1, 3, 3, 9]).isSorted 0 4) "equal neighbours"
  check ((IndexArray.ofArray #[1, 3, 3, 9]).isSorted 2 4) "equal neighbours outside the range"
  check (!(IndexArray.ofArray #[5, 3]).isSorted 0 2) "descending"
  check (x.isBounded 10 && !x.isBounded 9) "bounds of ofArray"

end NumLean.Tests.IndexArrayPredicates
