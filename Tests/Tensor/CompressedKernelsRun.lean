/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import Tests.Storage.UnsafeStorage
public import Tests.Storage.IndexArrayRun
public import Tests.Tensor.CompressedPatternRun

@[expose] public section

/-! Run-time tests of the counting kernel of `Tensor.countOffsets` (see the end of the file)
and of `CompressedPattern.Internal.linearCompiled` (`Tensor.Offsets.positions` of the pointers and the indices)
against its formula `Tensor.Offsets.Internal.positionsFormula`
(compiled as written, the cold branch of the dispatch): the valid cases of `Tests/Tensor/CompressedPatternRun.lean` (empty and full segments,
`nnz = 0`, `nOuter = 0`) and its random patterns, with the pointers and the indices in the 9 pairs of
storages (bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`), the indices small (`nInner = 8`) or close to the
storage bound, at `(so, si) = (nInner, 1)`, `(1, nOuter)` and `(1, 0)`, and at bounds that choose each
output storage and each arithmetic of the kernel (`USize` up to `USize.size`, `Nat` above), also with
`so` or `si` above `USize.size`. The kernel must apply (`positionsKernel` or `positionsKernelNat` on the
stores gives `some`, `kernelApplies`) on all of them (on a 64-bit platform). The search in one segment,
`Tensor.Offsets.Internal.searchSegment`, on the stores of the same patterns (empty segments, `nnz = 0`,
absent values) in the 9 pairs of storages, against `CompressedPattern.find`. -/

namespace NumLean.Tests.CompressedKernels

open NumLean NumLean.Tests.IndexArray NumLean.Tests.CompressedPattern

/-- The kernel of the dispatch of `positions` at `bound` applies to the stores of `p`: the kernel that
`Tensor.Offsets.Internal.positions` runs (`USize` arithmetic into the output entry type chosen from
`bound` up to `USize.size`, `Nat` arithmetic above) gives `some` on the stores of the pointers and the
indices, read through `unsafeStorage`. -/
unsafe def kernelApplies {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)
    (so si bound : Nat) : Bool :=
  NumLean.Tests.UnsafeStorage.unsafeWithStorage p.pointers.table fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage p.indices.table fun sx hx =>
      if bound ≤ USize.size then
        if bound ≤ 2 ^ 31 then
          (Tensor.Offsets.Internal.positionsKernel UInt32 sp hp sx hx so.toUSize si.toUSize).isSome
        else if bound ≤ 2 ^ 63 then
          (Tensor.Offsets.Internal.positionsKernel UInt64 sp hp sx hx so.toUSize si.toUSize).isSome
        else
          (Tensor.Offsets.Internal.positionsKernel Nat sp hp sx hx so.toUSize si.toUSize).isSome
      else
        (Tensor.Offsets.Internal.positionsKernelNat sp hp sx hx so si).isSome

/-- The bounds to try: the least one, and those around the thresholds of the output storages and of
the `USize` arithmetic. -/
def boundsFrom (least : Nat) : List Nat :=
  ([least, 2 ^ 31, 2 ^ 40, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 70, 2 ^ 80].filter
    (least ≤ ·)).eraseDups

/-- `positions so si` of `p` at every bound of `boundsFrom` against the formula: entries, the
storage chosen from the bound, and that the kernel applies. -/
unsafe def checkPositions {nOuter nInner : Nat} (tag : String) (p : CompressedPattern nOuter nInner)
    (so si : Nat) : IO Unit := do
  let values := (List.finRange p.nnz).map fun k => (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si
  let least := values.foldl max 0 + 1
  for bound in boundsFrom least do
    let tag := s!"{tag}, so {so}, si {si}, bound {bound}"
    if h : ∀ k : Fin p.nnz, (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si < bound then
      let got := CompressedPattern.Internal.linearCompiled p so si bound h
      let want := Tensor.Offsets.Internal.positionsFormula p.pointers p.indices.table so si bound h
      check (got.toList == want.toList) s!"positions ({tag}): {got.toList}, {want.toList}"
      check (got.toList == values) s!"positions listing ({tag})"
      check (width got == expectedWidth bound) s!"positions width ({tag}): {width got}"
      -- the kernel applies everywhere but at a fixed output width above `USize.size` (32-bit platforms)
      if bound ≤ USize.size || 2 ^ 63 < bound then
        check (kernelApplies p so si bound) s!"kernel applies ({tag})"
    else
      throw (IO.userError s!"CompressedKernels test failed: bound ({tag})")

/-- The pattern of a valid case with the pointers in the storage of bound `pb` and the indices in the
storage of bound `ib`; the inner indices are the offsets of the case (`nInner = 8`) if `small`,
`ib - 9 + offset` (`nInner = ib - 1`) otherwise. -/
unsafe def checkCase (c : Case) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) (small : Bool) :
    IO Unit := do
  let nOuter := c.ptrs.length - 1
  let nInner := if small then 8 else ib - 1
  let base := if small then 0 else nInner - 8
  let ptr : IndexArray (nOuter + 1) := IndexArray.ofFn pb (fun i => c.ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray c.offsets.length := IndexArray.ofFn ib
    (fun i => (base + c.offsets[i.1]!) % ib) (fun _ => Nat.mod_lt _ hib)
  let tag := s!"{c.name}, pointers {pb}, indices {ib}, small {small}"
  match CompressedPattern.mk? (nInner := nInner) ptr ind with
  | some p =>
    check (width p.pointers.table == expectedWidth pb && width p.indices.table == expectedWidth ib)
      s!"input widths ({tag})"
    checkPositions tag p nInner 1
    checkPositions tag p 1 nOuter
    checkPositions tag p 1 0
  | none => throw (IO.userError s!"CompressedKernels test failed: mk? ({tag})")

/-- The pointers by the definition: entry `s` is the number of keys below `s`. -/
def modelPointers (nSeg : Nat) (keys : List Nat) : List Nat :=
  (List.range (nSeg + 1)).map fun s => (keys.filter (· < s)).length

/-- `n` pseudo-random keys below `range`, sorted if `sorted`. -/
def keysOf (n range seed : Nat) (sorted : Bool) : List Nat :=
  let keys := (List.range n).map fun i => prng (seed + 17 * i) / 2 ^ 9 % range
  if sorted then (keys.toArray.qsort (· < ·)).toList else keys

/-- The counting kernel of `Tensor.Internal.countOffsets` at the output entry type `μ`, on the
store of the keys read through `unsafeStorage`: `some` where the kernel applies. -/
unsafe def countKernelAt (μ : Type) [IndexInteger μ] {n : Nat} (keys : IndexArray n) (nSeg : Nat) :
    Option (IndexArray.Storage (nSeg + 1)) :=
  NumLean.Tests.UnsafeStorage.unsafeWithStorage keys fun sk hk =>
    Tensor.Internal.countOffsetsKernel μ sk hk nSeg

/-- The compiled `countOffsets`, the kernel at each of the three output entry types, and the dispatch,
against the model and against the formula, for the keys in the storage of bound `kb`. -/
unsafe def checkCount (n nSeg range seed kb : Nat) (sorted : Bool) (hkb : 0 < kb) :
    IO Unit := do
  let keyList := keysOf n range seed sorted
  let tag := s!"n {n}, nSeg {nSeg}, range {range}, sorted {sorted}, key bound {kb}"
  let keys : IndexArray keyList.length := IndexArray.ofFn kb (fun i => keyList[i.1]! % kb)
    (fun _ => Nat.mod_lt _ hkb)
  check (keys.toList == keyList) s!"keys ({tag})"
  check (width keys == expectedWidth kb) s!"keys width ({tag})"
  let want := modelPointers nSeg keyList
  if hb : keys.Bounded nSeg then
    let got := Tensor.countOffsets nSeg keys hb
    check (got.toList == want) s!"countOffsets ({tag}): {got.toList}, {want}"
    check (width got == 32) s!"countOffsets width ({tag}): {width got}"
    check ((Tensor.Internal.countOffsetsFormula nSeg keys).toList == want)
      s!"countOffsetsFormula ({tag})"
    check (got.toList.length == nSeg + 1) s!"countOffsets size ({tag})"
    -- the kernel at each output entry type
    for (μ, w) in [(0, 32), (1, 64), (2, 0)] do
      let r := match μ with
        | 0 => countKernelAt UInt32 keys nSeg
        | 1 => countKernelAt UInt64 keys nSeg
        | _ => countKernelAt Nat keys nSeg
      match r with
      | some s =>
        let x : IndexArray (nSeg + 1) := Quot.mk _ s
        check (x.toList == want) s!"countOffsets kernel {w} ({tag})"
        check (width x == w) s!"countOffsets kernel width {w} ({tag}): {width x}"
      | none => throw (IO.userError s!"CompressedKernels test failed: kernel {w} does not apply ({tag})")
  else
    throw (IO.userError s!"CompressedKernels test failed: keys not bounded ({tag})")

/-- The sizes and the key ranges of the counting tests: `nSeg` above every key, empty segments,
`n = 0` and `nSeg = 0`. -/
def countShapes : List (Nat × Nat × Nat) :=
  [(0, 0, 1), (0, 1, 1), (0, 5, 1), (1, 1, 1), (1, 3, 3), (7, 3, 3), (7, 10, 10), (7, 400, 7),
    (300, 1, 1), (300, 5, 5), (300, 10, 10), (300, 400, 7), (300, 400, 400), (2, 400, 400)]

unsafe def runCount : IO Unit := do
  for (n, nSeg, range) in countShapes do
    for kb in bounds do
      for sorted in [false, true] do
        for seed in [1, 2, 3] do
          if hkb : 0 < kb then
            checkCount n nSeg range seed kb sorted hkb

/-- `Tensor.Offsets.Internal.searchSegment` of the segment `o` and the value `v`, on the stores of the
pointers and the indices of `p` read through `unsafeStorage`, with `nx = nnz`; `none` if the reads that
it asks for are not in the stores. -/
unsafe def searchSegmentAt {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner) (o v : Nat) :
    Option Nat :=
  NumLean.Tests.UnsafeStorage.unsafeWithStorage p.pointers.table fun sp _ =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage p.indices.table fun sx _ =>
      if hnx : p.nnz.toUSize.toNat ≤ IndexInteger.size sx then
        if ho : o.toUSize.toNat + 1 < IndexInteger.size sp then
          some (Tensor.Offsets.Internal.searchSegment sp sx p.nnz.toUSize hnx o.toUSize ho
            v.toUSize).toNat
        else none
      else none

/-- The search in every segment of `p` for the probes of `Tests/Tensor/CompressedPatternRun.lean` (the stored indices,
their neighbours, `0`, the last indices and the values around the storage thresholds below `USize.size`)
against `p.find`, with `p.nnz` for a value that the segment does not store. -/
unsafe def checkSearchSegment {nOuter nInner : Nat} (tag : String) (p : CompressedPattern nOuter nInner) :
    IO Unit := do
  let inds := (List.finRange p.nnz).map fun k => p.indices.table[k]
  for o in List.finRange nOuter do
    for v in (probes nInner inds).filter (· < USize.size) do
      let want := match p.find o v with
        | some k => k.1
        | none => p.nnz
      let got := searchSegmentAt p o.1 v
      check (got == some want) s!"searchSegment ({tag}, segment {o}, value {v}): {got}, {want}"

/-- The patterns of the valid and the random cases with the pointers in the storage of bound `pb` and the
indices in the storage of bound `ib`, the inner indices the offsets of the case (`nInner = 8`) if `small`,
and up to `nInner - 1` otherwise, with `nInner = min ib (2 ^ 40) - 1` (below `USize.size`, where the
search is specified). -/
unsafe def checkSearchCase (c : Case) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) (small : Bool) :
    IO Unit := do
  let nOuter := c.ptrs.length - 1
  let nInner := if small then 8 else min ib (2 ^ 40) - 1
  let base := if small then 0 else nInner - 8
  let ptr : IndexArray (nOuter + 1) := IndexArray.ofFn pb (fun i => c.ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray c.offsets.length := IndexArray.ofFn ib
    (fun i => (base + c.offsets[i.1]!) % ib) (fun _ => Nat.mod_lt _ hib)
  let tag := s!"{c.name}, pointers {pb}, indices {ib}, small {small}"
  match CompressedPattern.mk? (nInner := nInner) ptr ind with
  | some p =>
    check (width p.pointers.table == expectedWidth pb && width p.indices.table == expectedWidth ib)
      s!"search input widths ({tag})"
    checkSearchSegment tag p
  | none => throw (IO.userError s!"CompressedKernels test failed: search mk? ({tag})")

unsafe def runSearch : IO Unit := do
  for pb in bounds do
    for ib in bounds do
      if hpb : 0 < pb then
        if hib : 0 < ib then
          for c in (cases ++ randomCases).filter (·.valid) do
            checkSearchCase c pb ib hpb hib true
            checkSearchCase c pb ib hpb hib false

unsafe def run : IO Unit := do
  runCount
  runSearch
  for pb in bounds do
    for ib in bounds do
      if hpb : 0 < pb then
        if hib : 0 < ib then
          for c in (cases ++ randomCases).filter (·.valid) do
            checkCase c pb ib hpb hib true
            checkCase c pb ib hpb hib false

end NumLean.Tests.CompressedKernels
