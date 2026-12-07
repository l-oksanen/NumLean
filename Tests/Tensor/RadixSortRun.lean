/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import Tests.Storage.IndexArrayRun

@[expose] public section

/-! Run-time tests of the radix sort (`Tensor.radixSort?`, the kernel `Tensor.Internal.radixSortAt?` of `compress`): on the
three storages (indices stored for the bounds `2 ^ 31`, `2 ^ 40` and `2 ^ 70`, width checked), in the
one-pass and the multi-pass regime, on random entries with many duplicates, sorted, reversed and equal
entries, and `n = 0`, `n = 1`. The result is checked to be a permutation of `0, …, n - 1` along which the
entries are non-decreasing and equal entries keep their source order, and against the stable sort of
the model (`List.mergeSort`). Keys that are not below the bound are rejected. -/

namespace NumLean.Tests.RadixSort

open NumLean NumLean.Tests.IndexArray CooTensor.Internal Tensor.Internal
open NumLean.Tensor.Lemmas

/-- The index array of the entries `f i % sortBound`, stored for `storeBound`. -/
def store (n storeBound sortBound : Nat) (f : Nat → Nat) (h0 : 0 < sortBound)
    (h : sortBound ≤ storeBound) : IndexArray n :=
  IndexArray.ofFn (n := n) storeBound (fun i => f i.1 % sortBound)
    (fun _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ h0) h)

/-- The table of a lookup map as a list of `Nat`s. -/
def tableList {n : Nat} (perm : Tensor.LookupMap n n) : List Nat :=
  List.ofFn fun i : Fin n => perm.table[i]

/-- `perm` is a permutation of `0, …, n - 1`. -/
def isPermutation (n : Nat) (perm : List Nat) : Bool :=
  perm.length == n &&
    (perm.foldl (fun (seen : Option (Array Bool)) p =>
      seen.bind fun a => if h : p < a.size then (if a[p] then none else some (a.set p true)) else none)
      (some (Array.replicate n false))).isSome

/-- The entries `keys` read along `perm` are non-decreasing, and equal entries keep their source order. -/
def isStableSorted (keys : Array Nat) (perm : List Nat) : Bool :=
  let along := perm.map fun p => (keys[p]!, p)
  (along.zip along.tail).all fun ((a, p), (b, q)) => a < b || (a == b && p < q)

/-- The stable sort permutation of the model. -/
def modelPermutation (keys : Array Nat) : List Nat :=
  (List.range keys.size).mergeSort fun i j => keys[i]! ≤ keys[j]!

/-- The sort of the entries `f i % sortBound` stored for `storeBound`: the width, the regime
(`multi`: more than one pass), and the result against the model. -/
unsafe def checkSort (n storeBound sortBound : Nat) (f : Nat → Nat) (multi : Bool) (what : String) :
    IO Unit := do
  if h : 0 < sortBound ∧ sortBound ≤ storeBound then
    let x := store n storeBound sortBound f h.1 h.2
    let what := s!"{what} (n = {n}, stored for {storeBound}, sorted below {sortBound})"
    check (width x == expectedWidth storeBound) s!"{what}: width {width x}"
    check (decide (1 < (sortPlan n sortBound).2) == multi) s!"{what}: {(sortPlan n sortBound).2} passes"
    match Tensor.radixSort? sortBound x with
    | none => throw (IO.userError s!"CooTensor sort test failed: {what}: rejected")
    | some perm =>
      let keys := x.toList.toArray
      let p := tableList perm
      check (p.length == n) s!"{what}: table size {p.length}"
      check (isPermutation n p) s!"{what}: not a permutation: {p.take 20}"
      check (isStableSorted keys p) s!"{what}: not a stable sort"
      check (p == modelPermutation keys) s!"{what}: differs from the model"
  else
    throw (IO.userError s!"CooTensor sort test: bad bounds {sortBound}, {storeBound}")

/-- Entries not below the bound passed to the sort: `radixSort?` gives `none` exactly when an entry is not below the
bound, and a result is a permutation. -/
unsafe def checkOutOfRange (n storeBound sortBound : Nat) (what : String) : IO Unit := do
  if h : 0 < storeBound then
    let x := IndexArray.ofFn (n := n) storeBound (fun i => entry storeBound 17 i.1)
      (fun i => entry_lt storeBound 17 i.1 h)
    let allBelow := x.toList.all (· < sortBound)
    check (width x == expectedWidth storeBound) s!"{what}: width {width x}"
    match Tensor.radixSort? sortBound x with
    | none => check (!allBelow) s!"{what}: keys below the bound rejected"
    | some perm =>
      check allBelow s!"{what}: keys out of range accepted"
      check (isPermutation n (tableList perm)) s!"{what}: not a permutation"

/-- The entry patterns: random with many duplicates (a pool of `n / 8 + 1` values), random, sorted,
reversed, all equal. -/
def patterns (n sortBound : Nat) : List (String × (Nat → Nat)) :=
  [("duplicates", fun i => entry sortBound 5 (i % (n / 8 + 1))),
   ("random", fun i => entry sortBound 11 i),
   ("sorted", fun i => i * (sortBound / (n + 1))),
   ("reversed", fun i => (n - i) * (sortBound / (n + 1))),
   ("equal", fun _ => sortBound - 1)]

unsafe def run : IO Unit := do
  for n in [0, 1, 2, 7, 300, 5000] do
    for storeBound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
      -- one pass: entries below `1000`, and below `2 ^ 16`, in each storage
      for sortBound in [1, 1000, 2 ^ 16] do
        for (name, f) in patterns n sortBound do
          checkSort n storeBound sortBound f false s!"one pass, {name}"
      -- several passes: entries below the storage bound, and bounds that are not powers of two
      for sortBound in [storeBound, storeBound - 3, 2 ^ 16 + 5] do
        for (name, f) in patterns n sortBound do
          checkSort n storeBound sortBound f (decide (max (2 * n) (2 ^ 16) < sortBound))
            s!"passes, {name}"
    -- the `Nat` storage above `2 ^ 64`, where the digits are computed on `Nat`s
    for sortBound in [2 ^ 64 + 1, 2 ^ 65 + 3, 2 ^ 70] do
      for (name, f) in patterns n sortBound do
        checkSort n (2 ^ 70) sortBound f true s!"Nat digits, {name}"
    for storeBound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
      for sortBound in [0, 1, 1000, 2 ^ 20] do
        checkOutOfRange n storeBound sortBound s!"n = {n}, stored for {storeBound}, bound {sortBound}"
  -- one pass with more than `2 ^ 16` buckets (`bound ≤ 2 * n`)
  for storeBound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
    for (name, f) in patterns 40000 80000 do
      checkSort 40000 storeBound 80000 f false s!"one large pass, {name}"

end NumLean.Tests.RadixSort
