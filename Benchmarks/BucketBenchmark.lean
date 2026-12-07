/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
`Tensor.bucket?`, its parts, `LookupMap`/gather and `Ragged` on index arrays.

Only the input helpers (`mkKeys64`, `mkKeys32`, `mkTable`, `mkLookupTable`, `mkOffsets`, `idxAt`) name the storage of
the index arrays, so changing it changes only them. The keys and the table are filled in place in a `Buffer UInt64` (or
`UInt32`) and wrapped as an `IndexArray` with `IndexArray.ofBuffer`, without a copy. Inputs are built outside the timed
region. The timed units are `@[noinline]` `IO` functions and every result is consumed (a size and an entry), so the work
is not optimised away.

Rows (`N = 10⁶` keys/elements, `4096` buckets, `M = 10⁵` segments):
* `bucket?` (whole), the range test and the counting sort, in ns per key: at 64-bit keys (comparable with the row of
  the baseline of `indirectBenchmark`'s `bucket_u64`) and at 32-bit keys; its parts: `countOffsets` alone (per key: one
  counting pass and one prefix pass), `Tensor.Internal.bucketTables` (the counting sort without the range check, per key)
  and the certificate check `Bucketed.mkLinear?` of the tables of a `bucket?` (per key; `bucket?` itself checks no
  certificate);
* `LookupMap.mk?` on a permutation table (per entry) and `Tensor.gather` of a `Float^[N]`
  (per element);
* `Ragged.mk?` (the `Offsets` check, per offset) and a pass summing `finish i - start i` over
  all segments (per segment);
* a reference row that does not depend on the index storage: the sum of a core `FloatArray` of `N` elements.

Each trial times every row once, the order rotating from trial to trial; a row reports the best of
`trials` trials, in ns per unit.

Run it pinned to an idle odd P-core thread:
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/bucketBenchmark`.
-/

open NumLean NumLean.Tensor

namespace Benchmarks.BucketBenchmark

/-! ### Input helpers (the only code that names the storage of the index arrays) -/

/-- Scrambled keys in `[0, nBuckets)` in 64-bit words, filled in place (no `push`). -/
def keyBuffer64 (n nBuckets : Nat) : Buffer UInt64 := Id.run do
  let mut a : Buffer UInt64 := Buffer.replicate n 0
  for i in [0:n] do
    a := a.set! i ((i * 2654435761) % nBuckets).toUInt64
  return a

/-- The same keys in 32-bit words. -/
def keyBuffer32 (n nBuckets : Nat) : Buffer UInt32 := Id.run do
  let mut a : Buffer UInt32 := Buffer.replicate n 0
  for i in [0:n] do
    a := a.set! i ((i * 2654435761) % nBuckets).toUInt32
  return a

/-- The keys in 64-bit words as an `IndexArray` (`IndexArray.ofBuffer`, no copy). -/
def mkKeys64 (n nBuckets : Nat) : Option (IndexArray n) :=
  let keys := keyBuffer64 n nBuckets
  if h : keys.size = n then some (IndexArray.ofBuffer keys h) else none

/-- The keys in 32-bit words as an `IndexArray` (`IndexArray.ofBuffer`, no copy). -/
def mkKeys32 (n nBuckets : Nat) : Option (IndexArray n) :=
  let keys := keyBuffer32 n nBuckets
  if h : keys.size = n then some (IndexArray.ofBuffer keys h) else none

/-- A permutation table of `n` entries (`i ↦ i * 2654435761 mod n`; a bijection when `n` is
coprime to `2654435761`, as for `n = 10⁶`; the lookup check does not depend on it), as an `IndexArray`
(`IndexArray.ofBuffer`, no copy). -/
def mkLookupTable (n : Nat) : Option (IndexArray n) :=
  let table : Buffer UInt64 := Id.run do
    let mut a : Buffer UInt64 := Buffer.replicate n 0
    for i in [0:n] do
      a := a.set! i ((i * 2654435761) % n).toUInt64
    return a
  if h : table.size = n then some (IndexArray.ofBuffer table h) else none

/-- `m + 1` CSR offsets over `n` values, `offsets[i] = i * n / m`, as an `IndexArray` (`none` if an offset is
above `n`, which it is not for `m > 0`). -/
def mkOffsets (m n : Nat) : Option (IndexArray (m + 1)) :=
  IndexArray.ofFn? (n + 1) fun i : Fin (m + 1) => i.1 * n / m

/-- Entry `i` of an index array (`0` out of range). -/
def idxAt {n : Nat} (a : IndexArray n) (i : Nat) : Nat :=
  if h : i < n then a[(⟨i, h⟩ : Fin n)] else 0

/-! ### Timed units -/

/-- A checksum of an optional bucketing: one entry of each table and the last offset. -/
def sumBucketed {nBuckets n : Nat} : Option (Bucketed nBuckets n) → Nat
  | some b => idxAt b.permutation (n / 2) + idxAt b.inverse (n / 3) + idxAt b.offsets.table nBuckets
  | none => 0

@[noinline] def bucketWhole {n : Nat} (nBuckets : Nat) (keys : IndexArray n) : IO Nat :=
  pure (sumBucketed (bucket? nBuckets keys))

@[noinline] def countOffsetsWork {n : Nat} (nBuckets : Nat) (keys : IndexArray n)
    (h : keys.Bounded nBuckets) : IO Nat :=
  let offsets := countOffsets nBuckets keys h
  pure (idxAt offsets 7 + idxAt offsets nBuckets)

@[noinline] def tablesWork {n : Nat} (nBuckets : Nat) (keys : IndexArray n)
    (h : keys.Bounded nBuckets) : IO Nat :=
  let (permutation, inverse, offsets) := Internal.bucketTables nBuckets keys h
  pure (idxAt permutation 7 + idxAt inverse 11 + idxAt offsets nBuckets)

@[noinline] def linearWork {n nBuckets : Nat} (keys permutation inverse : IndexArray n)
    (offsets : IndexArray (nBuckets + 1)) : IO Nat :=
  pure (if (Bucketed.mkLinear? nBuckets keys permutation inverse offsets).isSome then 1 else 0)

@[noinline] def lookupWork (n : Nat) (table : IndexArray n) : IO Nat :=
  pure (if (LookupMap.mk? n table).isSome then 1 else 0)

@[noinline] def gatherWork {n : Nat} (xs : Float^[n]) (map : LookupMap n n) : IO Float :=
  let ys := Tensor.gather xs map
  pure (if h : n / 2 < n then ys[(⟨n / 2, h⟩ : Fin n)] + ys[(⟨n / 3, by omega⟩ : Fin n)] else 0.0)

@[noinline] def raggedMkWork {m n : Nat} (values : Float^[n]) (offsets : IndexArray (m + 1)) : IO Nat :=
  pure (if (Ragged.mk? values offsets).isSome then 1 else 0)

@[noinline] def raggedPassWork {m n : Nat} (r : Ragged Float m n) : IO Nat := do
  let mut acc := 0
  for i in [0:m] do
    if h : i < m then
      acc := acc + (r.finish ⟨i, h⟩ - r.start ⟨i, h⟩)
  pure acc

@[noinline] def refWork (xs : FloatArray) : IO Float := do
  let mut acc := 0.0
  for i in [0:xs.size] do
    acc := acc + xs.get! i
  pure acc

/-! ### Harness -/

structure Row where
  name : String
  per : String
  /-- Units of work per call (the divisor of the time). -/
  units : Nat
  /-- One timed call; returns a checksum that is consumed. -/
  run : IO Float

instance : Inhabited Row := ⟨⟨"", "", 1, pure 0.0⟩⟩

def trials : Nat := 8

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

def report (N nBuckets M : Nat) (rows : Array Row) : IO Unit := do
  let k := rows.size
  let mut best : Array Nat := Array.replicate k 0
  let mut guardSum := 0.0
  for r in rows do
    guardSum := guardSum + (← r.run)
  for t in [0:trials] do
    for j in [0:k] do
      let m := (j + t) % k
      let t0 ← IO.monoNanosNow
      let g ← rows[m]!.run
      let t1 ← IO.monoNanosNow
      guardSum := guardSum + g
      if t == 0 || t1 - t0 < best[m]! then best := best.set! m (t1 - t0)
  IO.println s!"N={N} buckets={nBuckets} M={M}; best of {trials} trials, ns per unit"
  for m in [0:k] do
    let r : Row := rows[m]!
    let ns := Float.ofNat best[m]! / Float.ofNat r.units
    IO.println s!"{padRight 32 r.name}{padRight 22 (toString ns ++ " ns/" ++ r.per)}"
  IO.println s!"(checksum {guardSum})"

def main : IO Unit := do
  let N := 1000000
  let nBuckets := 4096
  let M := 100000
  -- inputs
  let some keys64 := mkKeys64 N nBuckets
    | throw <| IO.userError "bucket bench: the 64-bit keys have the wrong size"
  let some keys32 := mkKeys32 N nBuckets
    | throw <| IO.userError "bucket bench: the 32-bit keys have the wrong size"
  if hb : keys64.Bounded nBuckets then
    let some bucketed := bucket? nBuckets keys64
      | throw <| IO.userError "bucket bench: the keys are out of range"
    let some table := mkLookupTable N
      | throw <| IO.userError "bucket bench: the lookup table has the wrong size"
    let xs : Float^[N] := Tensor.ofFn fun i : Fin N => Float.ofNat i.val
    let some map := LookupMap.mk? N table
      | throw <| IO.userError "bucket bench: the lookup table is invalid"
    let some raggedOffsets := mkOffsets M N
      | throw <| IO.userError "bucket bench: the ragged offsets do not fit"
    let some ragged := Ragged.mk? xs raggedOffsets
      | throw <| IO.userError "bucket bench: the ragged offsets are invalid"
    let ref := Id.run do
      let mut a := FloatArray.emptyWithCapacity N
      for i in [0:N] do
        a := a.push (Float.ofNat i)
      return a
    let rows : Array Row := #[
      ⟨"bucket? (whole), 64-bit keys", "key", N, do return (← bucketWhole nBuckets keys64).toFloat⟩,
      ⟨"bucket? (whole), 32-bit keys", "key", N, do return (← bucketWhole nBuckets keys32).toFloat⟩,
      ⟨"countOffsets", "key", N, do return (← countOffsetsWork nBuckets keys64 hb).toFloat⟩,
      ⟨"Internal.bucketTables", "key", N, do return (← tablesWork nBuckets keys64 hb).toFloat⟩,
      ⟨"Bucketed.mkLinear?", "key", N,
        do return (← linearWork bucketed.keys bucketed.permutation bucketed.inverse bucketed.offsets.table).toFloat⟩,
      ⟨"LookupMap.mk?", "entry", N, do return (← lookupWork N table).toFloat⟩,
      ⟨"Tensor.gather", "element", N, gatherWork xs map⟩,
      ⟨"Ragged.mk?", "offset", M + 1,
        do return (← raggedMkWork xs raggedOffsets).toFloat⟩,
      ⟨"Ragged pass (finish - start)", "segment", M, do return (← raggedPassWork ragged).toFloat⟩,
      ⟨"reference: FloatArray sum", "element", N, refWork ref⟩]
    report N nBuckets M rows
  else throw <| IO.userError "bucket bench: the keys are out of range"

end Benchmarks.BucketBenchmark

def main : IO Unit := Benchmarks.BucketBenchmark.main
