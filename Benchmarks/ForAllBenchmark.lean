/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean.Storage.Buffer
import NumLean.Storage.BufferLemmas
import NumLean.Storage.Buffer.Ops
import NumLean.Storage.Buffer.OpsLemmas
import NumLean.Storage.Internal.BufferOps
import NumLean.Storage.Buffer.Build
import NumLean.Storage.Buffer.BuildLemmas
import NumLean.Storage.Internal.BufferBuild
import NumLean.Storage.Internal.BufferBuildMap
import NumLean.Storage.Internal.BufferBuildBlocks
import NumLean.Interface.Host.Buffer
import NumLean.Storage.ByteRepr.Instances
import NumLean.Loop
import NumLean.Index.Shape
import NumLean.Index.ShapeLemmas

open NumLean NumLean.Tensor

namespace Benchmarks.ForAllBenchmark

structure Stats where
  sum : Float
  norm2 : Float
  max : Float
  min : Float
deriving Inhabited

def Stats.checksum (s : Stats) : Float :=
  s.sum + s.norm2 + s.max + s.min

def arraySize : Nat := 1000000

def uint64ArraySize : UInt64 := UInt64.ofNat arraySize

theorem uint64ArraySize_toNat : uint64ArraySize.toNat = arraySize := by
  simp [uint64ArraySize, arraySize]

def rank3Dim : Nat := 100

def rank3Size : Nat := rank3Dim * rank3Dim * rank3Dim

def rank3DimUInt64 : UInt64 := UInt64.ofNat rank3Dim

def makeFloatArray (n salt : Nat) : FloatArray :=
  FloatArray.mk <| Array.ofFn fun i : Fin n =>
    Float.ofNat ((i.1 * 17 + salt * 31 + 13) % 1024) / 1024.0

theorem makeFloatArray_size (n salt : Nat) : (makeFloatArray n salt).size = n := by
  unfold makeFloatArray FloatArray.size
  exact Array.size_ofFn

partial def statsTailLoop (xs : FloatArray) (i : Nat)
    (sum norm2 max min : Float) : Stats :=
  if h : i < xs.size then
    let x := xs.get i h
    statsTailLoop xs (i + 1)
      (sum + x)
      (norm2 + x * x)
      (if max < x then x else max)
      (if x < min then x else min)
  else
    { sum, norm2, max, min }

def statsTail (xs : FloatArray) : Stats :=
  statsTailLoop xs 0 0.0 0.0 (-1.0) 2.0

def statsFor (xs : FloatArray) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for h : i in 0...xs.size do
    have hi : i < xs.size := by
      simp only [Membership.mem] at h
      omega
    let x := xs.get i hi
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

set_option backward.do.legacy false in
def statsForAll (xs : FloatArray) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for_all h : i in 0...xs.size do
    have hi : i < xs.size := by
      simp only [Membership.mem] at h
      omega
    let x := xs.get i hi
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

set_option backward.do.legacy false in
def statsUInt64ForAll (xs : FloatArray) (hxs : xs.size = arraySize) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for_all h : i in ((0 : UInt64)...uint64ArraySize) do
    have hi : i.toNat < xs.size := by
      have hlt : i.toNat < uint64ArraySize.toNat := UInt64.lt_iff_toNat_lt.mp h.2
      have hupper : uint64ArraySize.toNat = arraySize := uint64ArraySize_toNat
      omega
    let x := xs.get i.toNat hi
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

partial def statsUInt64TailLoop (xs : FloatArray) (hxs : xs.size = arraySize)
    (i : UInt64) (sum norm2 max min : Float) : Stats :=
  if h : i < uint64ArraySize then
    have hi : i.toNat < xs.size := by
      have hlt : i.toNat < uint64ArraySize.toNat := UInt64.lt_iff_toNat_lt.mp h
      have hupper : uint64ArraySize.toNat = arraySize := uint64ArraySize_toNat
      omega
    let x := xs.get i.toNat hi
    statsUInt64TailLoop xs hxs (i + 1)
      (sum + x)
      (norm2 + x * x)
      (if max < x then x else max)
      (if x < min then x else min)
  else
    { sum, norm2, max, min }

def statsUInt64Tail (xs : FloatArray) (hxs : xs.size = arraySize) : Stats :=
  statsUInt64TailLoop xs hxs 0 0.0 0.0 (-1.0) 2.0

def statsUInt64For (xs : FloatArray) (hxs : xs.size = arraySize) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for h : i in ((0 : UInt64)...uint64ArraySize) do
    have hi : i.toNat < xs.size := by
      have hlt : i.toNat < uint64ArraySize.toNat := UInt64.lt_iff_toNat_lt.mp h.2
      have hupper : uint64ArraySize.toNat = arraySize := uint64ArraySize_toNat
      omega
    let x := xs.get i.toNat hi
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

def statsRank3NatFor (xs : FloatArray) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for i in 0...rank3Dim do
    for j in 0...rank3Dim do
      for k in 0...rank3Dim do
        let flat := (i * rank3Dim + j) * rank3Dim + k
        let x := xs.get! flat
        sum := sum + x
        norm2 := norm2 + x * x
        max := if max < x then x else max
        min := if x < min then x else min
  return { sum, norm2, max, min }

def statsRank3UInt64For (xs : FloatArray) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for i in ((0 : UInt64)...rank3DimUInt64) do
    for j in ((0 : UInt64)...rank3DimUInt64) do
      for k in ((0 : UInt64)...rank3DimUInt64) do
        let flat := (i * rank3DimUInt64 + j) * rank3DimUInt64 + k
        let x := xs.get! flat.toNat
        sum := sum + x
        norm2 := norm2 + x * x
        max := if max < x then x else max
        min := if x < min then x else min
  return { sum, norm2, max, min }

partial def statsRank3NatTailLoop (xs : FloatArray) (i j k : Nat)
    (sum norm2 max min : Float) : Stats :=
  if i < rank3Dim then
    if j < rank3Dim then
      if k < rank3Dim then
        let flat := (i * rank3Dim + j) * rank3Dim + k
        let x := xs.get! flat
        statsRank3NatTailLoop xs i j (k + 1)
          (sum + x)
          (norm2 + x * x)
          (if max < x then x else max)
          (if x < min then x else min)
      else
        statsRank3NatTailLoop xs i (j + 1) 0 sum norm2 max min
    else
      statsRank3NatTailLoop xs (i + 1) 0 0 sum norm2 max min
  else
    { sum, norm2, max, min }

def statsRank3NatTail (xs : FloatArray) : Stats :=
  statsRank3NatTailLoop xs 0 0 0 0.0 0.0 (-1.0) 2.0

partial def statsRank3UInt64TailLoop (xs : FloatArray) (i j k : UInt64)
    (sum norm2 max min : Float) : Stats :=
  if i < rank3DimUInt64 then
    if j < rank3DimUInt64 then
      if k < rank3DimUInt64 then
        let flat := (i * rank3DimUInt64 + j) * rank3DimUInt64 + k
        let x := xs.get! flat.toNat
        statsRank3UInt64TailLoop xs i j (k + 1)
          (sum + x)
          (norm2 + x * x)
          (if max < x then x else max)
          (if x < min then x else min)
      else
        statsRank3UInt64TailLoop xs i (j + 1) 0 sum norm2 max min
    else
      statsRank3UInt64TailLoop xs (i + 1) 0 0 sum norm2 max min
  else
    { sum, norm2, max, min }

def statsRank3UInt64Tail (xs : FloatArray) : Stats :=
  statsRank3UInt64TailLoop xs 0 0 0 0.0 0.0 (-1.0) 2.0

set_option backward.do.legacy false in
def statsHTupleNatForAll (xs : FloatArray) : Stats := Id.run do
  let shape : Shape _ := h(rank3Dim, rank3Dim, rank3Dim)
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for_all h(i, j, k) in 0...shape do
    let flat := (i * rank3Dim + j) * rank3Dim + k
    let x := xs.get! flat
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

set_option backward.do.legacy false in
def statsHTupleUInt64ForAll (xs : FloatArray) : Stats := Id.run do
  let shape : HTuple UInt64 _ := h(rank3DimUInt64, rank3DimUInt64, rank3DimUInt64)
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for_all h(i, j, k) in 0...shape do
    let flat := (i * rank3DimUInt64 + j) * rank3DimUInt64 + k
    let x := xs.get! flat.toNat
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

/-! ### `Buffer Float` variants

The same statistics loops over the packed `Buffer Float` payload of `Float^[…]`; the `FloatArray`
rows above stay as the baseline. The `get!` rows read with `Buffer.getD xs i 0.0`, which is what
`FloatArray.get!` does at run time (`lean_float_array_get` returns `0.0` out of bounds). -/

def makeBuffer (n salt : Nat) : Buffer Float :=
  Buffer.ofFn n fun i =>
    Float.ofNat ((i.1 * 17 + salt * 31 + 13) % 1024) / 1024.0

theorem makeBuffer_size (n salt : Nat) : (makeBuffer n salt).size = n := by
  simp [makeBuffer]

partial def statsTailLoopBuf (xs : Buffer Float) (i : Nat)
    (sum norm2 max min : Float) : Stats :=
  if h : i < xs.size then
    let x := xs.get i h
    statsTailLoopBuf xs (i + 1)
      (sum + x)
      (norm2 + x * x)
      (if max < x then x else max)
      (if x < min then x else min)
  else
    { sum, norm2, max, min }

def statsTailBuf (xs : Buffer Float) : Stats :=
  statsTailLoopBuf xs 0 0.0 0.0 (-1.0) 2.0

def statsForBuf (xs : Buffer Float) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for h : i in 0...xs.size do
    have hi : i < xs.size := by
      simp only [Membership.mem] at h
      omega
    let x := xs.get i hi
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

set_option backward.do.legacy false in
def statsForAllBuf (xs : Buffer Float) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for_all h : i in 0...xs.size do
    have hi : i < xs.size := by
      simp only [Membership.mem] at h
      omega
    let x := xs.get i hi
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

set_option backward.do.legacy false in
def statsUInt64ForAllBuf (xs : Buffer Float) (hxs : xs.size = arraySize) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for_all h : i in ((0 : UInt64)...uint64ArraySize) do
    have hi : i.toNat < xs.size := by
      have hlt : i.toNat < uint64ArraySize.toNat := UInt64.lt_iff_toNat_lt.mp h.2
      have hupper : uint64ArraySize.toNat = arraySize := uint64ArraySize_toNat
      omega
    let x := xs.get i.toNat hi
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

partial def statsUInt64TailLoopBuf (xs : Buffer Float) (hxs : xs.size = arraySize)
    (i : UInt64) (sum norm2 max min : Float) : Stats :=
  if h : i < uint64ArraySize then
    have hi : i.toNat < xs.size := by
      have hlt : i.toNat < uint64ArraySize.toNat := UInt64.lt_iff_toNat_lt.mp h
      have hupper : uint64ArraySize.toNat = arraySize := uint64ArraySize_toNat
      omega
    let x := xs.get i.toNat hi
    statsUInt64TailLoopBuf xs hxs (i + 1)
      (sum + x)
      (norm2 + x * x)
      (if max < x then x else max)
      (if x < min then x else min)
  else
    { sum, norm2, max, min }

def statsUInt64TailBuf (xs : Buffer Float) (hxs : xs.size = arraySize) : Stats :=
  statsUInt64TailLoopBuf xs hxs 0 0.0 0.0 (-1.0) 2.0

def statsUInt64ForBuf (xs : Buffer Float) (hxs : xs.size = arraySize) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for h : i in ((0 : UInt64)...uint64ArraySize) do
    have hi : i.toNat < xs.size := by
      have hlt : i.toNat < uint64ArraySize.toNat := UInt64.lt_iff_toNat_lt.mp h.2
      have hupper : uint64ArraySize.toNat = arraySize := uint64ArraySize_toNat
      omega
    let x := xs.get i.toNat hi
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

def statsRank3NatForBuf (xs : Buffer Float) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for i in 0...rank3Dim do
    for j in 0...rank3Dim do
      for k in 0...rank3Dim do
        let flat := (i * rank3Dim + j) * rank3Dim + k
        let x := xs.getD flat 0.0
        sum := sum + x
        norm2 := norm2 + x * x
        max := if max < x then x else max
        min := if x < min then x else min
  return { sum, norm2, max, min }

def statsRank3UInt64ForBuf (xs : Buffer Float) : Stats := Id.run do
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for i in ((0 : UInt64)...rank3DimUInt64) do
    for j in ((0 : UInt64)...rank3DimUInt64) do
      for k in ((0 : UInt64)...rank3DimUInt64) do
        let flat := (i * rank3DimUInt64 + j) * rank3DimUInt64 + k
        let x := xs.getD flat.toNat 0.0
        sum := sum + x
        norm2 := norm2 + x * x
        max := if max < x then x else max
        min := if x < min then x else min
  return { sum, norm2, max, min }

partial def statsRank3NatTailLoopBuf (xs : Buffer Float) (i j k : Nat)
    (sum norm2 max min : Float) : Stats :=
  if i < rank3Dim then
    if j < rank3Dim then
      if k < rank3Dim then
        let flat := (i * rank3Dim + j) * rank3Dim + k
        let x := xs.getD flat 0.0
        statsRank3NatTailLoopBuf xs i j (k + 1)
          (sum + x)
          (norm2 + x * x)
          (if max < x then x else max)
          (if x < min then x else min)
      else
        statsRank3NatTailLoopBuf xs i (j + 1) 0 sum norm2 max min
    else
      statsRank3NatTailLoopBuf xs (i + 1) 0 0 sum norm2 max min
  else
    { sum, norm2, max, min }

def statsRank3NatTailBuf (xs : Buffer Float) : Stats :=
  statsRank3NatTailLoopBuf xs 0 0 0 0.0 0.0 (-1.0) 2.0

partial def statsRank3UInt64TailLoopBuf (xs : Buffer Float) (i j k : UInt64)
    (sum norm2 max min : Float) : Stats :=
  if i < rank3DimUInt64 then
    if j < rank3DimUInt64 then
      if k < rank3DimUInt64 then
        let flat := (i * rank3DimUInt64 + j) * rank3DimUInt64 + k
        let x := xs.getD flat.toNat 0.0
        statsRank3UInt64TailLoopBuf xs i j (k + 1)
          (sum + x)
          (norm2 + x * x)
          (if max < x then x else max)
          (if x < min then x else min)
      else
        statsRank3UInt64TailLoopBuf xs i (j + 1) 0 sum norm2 max min
    else
      statsRank3UInt64TailLoopBuf xs (i + 1) 0 0 sum norm2 max min
  else
    { sum, norm2, max, min }

def statsRank3UInt64TailBuf (xs : Buffer Float) : Stats :=
  statsRank3UInt64TailLoopBuf xs 0 0 0 0.0 0.0 (-1.0) 2.0

set_option backward.do.legacy false in
def statsHTupleNatForAllBuf (xs : Buffer Float) : Stats := Id.run do
  let shape : Shape _ := h(rank3Dim, rank3Dim, rank3Dim)
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for_all h(i, j, k) in 0...shape do
    let flat := (i * rank3Dim + j) * rank3Dim + k
    let x := xs.getD flat 0.0
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

set_option backward.do.legacy false in
def statsHTupleUInt64ForAllBuf (xs : Buffer Float) : Stats := Id.run do
  let shape : HTuple UInt64 _ := h(rank3DimUInt64, rank3DimUInt64, rank3DimUInt64)
  let mut sum := 0.0
  let mut norm2 := 0.0
  let mut max := -1.0
  let mut min := 2.0
  for_all h(i, j, k) in 0...shape do
    let flat := (i * rank3DimUInt64 + j) * rank3DimUInt64 + k
    let x := xs.getD flat.toNat 0.0
    sum := sum + x
    norm2 := norm2 + x * x
    max := if max < x then x else max
    min := if x < min then x else min
  return { sum, norm2, max, min }

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

def printBenchHeader : IO Unit := do
  IO.println s!"{padRight 34 "method"}{padRight 16 "range"}{padRight 10 "index"}{padRight 10 "n"}{padRight 12 "total"}{padRight 18 "per-run"}checksum"
  IO.println (String.ofList (List.replicate 130 '-'))

def printBenchRow (index range n method total perRun checksum : String) : IO Unit := do
  IO.println s!"{padRight 34 method}{padRight 16 range}{padRight 10 index}{padRight 10 n}{padRight 12 total}{padRight 18 perRun}{checksum}"

/-- Times the `FloatArray` body `base` and the `Buffer Float` body `buf` of one row pair, `runs`
times each after one warm-up run of each, alternately run by run (`base` first in even runs, `buf`
first in odd runs), each run on the nanosecond clock. Prints the `base` row, then the `buf` row
(`method ++ " [Buffer Float]"`). The pairing is what makes their ratio a measurement: the
benchmark machine's P-core clock moves between 1.6 and 3.6 GHz within one execution (power
limits shared with other processes), so two rows timed one after the other differed by up to 1.7
on identical machine code. -/
def timePair (index range n method : String) (runs : Nat) (base buf : Nat → IO Float) :
    IO Unit := do
  let warmToken ← IO.monoMsNow
  let mut guardBase ← base warmToken
  let mut guardBuf ← buf warmToken
  let mut nsBase := 0
  let mut nsBuf := 0
  for run in [0:runs] do
    let token ← IO.monoMsNow
    if run % 2 == 0 then
      let t0 ← IO.monoNanosNow
      guardBase ← base (token + run)
      let t1 ← IO.monoNanosNow
      guardBuf ← buf (token + run)
      let t2 ← IO.monoNanosNow
      nsBase := nsBase + (t1 - t0)
      nsBuf := nsBuf + (t2 - t1)
    else
      let t0 ← IO.monoNanosNow
      guardBuf ← buf (token + run)
      let t1 ← IO.monoNanosNow
      guardBase ← base (token + run)
      let t2 ← IO.monoNanosNow
      nsBuf := nsBuf + (t1 - t0)
      nsBase := nsBase + (t2 - t1)
  -- total in whole ms, ms per run from the nanosecond clock (ns resolution)
  let perRun (ns : Nat) : Float := if runs == 0 then 0.0 else Float.ofNat ns / 1e6 / Float.ofNat runs
  printBenchRow index range n method s!"{nsBase / 1000000}ms" s!"{perRun nsBase}ms/run"
    s!"{guardBase}"
  printBenchRow index range n s!"{method} [Buffer Float]" s!"{nsBuf / 1000000}ms"
    s!"{perRun nsBuf}ms/run" s!"{guardBuf}"

def run : IO Unit := do
  IO.println "for_all benchmark payload: FloatArray (baseline) and Buffer Float statistics"
  IO.println "Computes sum, squared norm, maximum, and minimum."
  printBenchHeader
  let salt ← IO.monoMsNow
  let xs := makeFloatArray arraySize salt
  have hxs : xs.size = arraySize := by
    simpa [xs] using makeFloatArray_size arraySize salt
  let bxs := makeBuffer arraySize salt
  have hbxs : bxs.size = arraySize := makeBuffer_size arraySize salt
  timePair "Nat" "0...n" s!"{arraySize}" "tail recursive" 64
    (fun token =>
      let s := statsTail xs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsTailBuf bxs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "Nat" "0...n" s!"{arraySize}" "direct for" 64
    (fun token =>
      let s := statsFor xs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsForBuf bxs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "Nat" "0...n" s!"{arraySize}" "for_all" 64
    (fun token =>
      let s := statsForAll xs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsForAllBuf bxs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "UInt64" "0...n" s!"{arraySize}" "tail recursive" 64
    (fun token =>
      let s := statsUInt64Tail xs hxs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsUInt64TailBuf bxs hbxs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "UInt64" "0...n" s!"{arraySize}" "direct for" 64
    (fun token =>
      let s := statsUInt64For xs hxs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsUInt64ForBuf bxs hbxs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "UInt64" "0...n" s!"{arraySize}" "for_all" 64
    (fun token =>
      let s := statsUInt64ForAll xs hxs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsUInt64ForAllBuf bxs hbxs
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  let tensor := makeFloatArray rank3Size (salt + 1)
  let btensor := makeBuffer rank3Size (salt + 1)
  timePair "Nat" "0...h(n,n,n)" s!"{rank3Dim}" "tail recursive" 64
    (fun token =>
      let s := statsRank3NatTail tensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsRank3NatTailBuf btensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "Nat" "0...h(n,n,n)" s!"{rank3Dim}" "direct nested" 64
    (fun token =>
      let s := statsRank3NatFor tensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsRank3NatForBuf btensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "Nat" "0...h(n,n,n)" s!"{rank3Dim}" "for_all" 64
    (fun token =>
      let s := statsHTupleNatForAll tensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsHTupleNatForAllBuf btensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "UInt64" "0...h(n,n,n)" s!"{rank3Dim}" "tail recursive" 64
    (fun token =>
      let s := statsRank3UInt64Tail tensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsRank3UInt64TailBuf btensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "UInt64" "0...h(n,n,n)" s!"{rank3Dim}" "direct nested" 64
    (fun token =>
      let s := statsRank3UInt64For tensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsRank3UInt64ForBuf btensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
  timePair "UInt64" "0...h(n,n,n)" s!"{rank3Dim}" "for_all" 64
    (fun token =>
      let s := statsHTupleUInt64ForAll tensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))
    (fun token =>
      let s := statsHTupleUInt64ForAllBuf btensor
      pure (s.checksum + Float.ofNat (token % 7) * 0.000001))

end Benchmarks.ForAllBenchmark

def main : IO Unit :=
  Benchmarks.ForAllBenchmark.run
