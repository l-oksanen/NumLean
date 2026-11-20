import NumLean

/-!
`Tensor.bucket?`, its parts, `LookupMap`/gather and `Ragged` on packed index arrays.

Only the input helpers (`Idx`, `idxOfFn`, `idxSize`, `idxAt`, `mkKeys`, `mkTable`, `mkLookupTable`, `mkOffsets`)
name the index array type, so changing the storage of the indices changes only them. Inputs are
built outside the timed region. The timed units are `@[noinline]` `IO` functions and every result is
consumed (a size and an entry), so the work is not optimised away.

Rows (`N = 10⁶` keys/elements, `4096` buckets, `M = 10⁵` segments):
* `bucket?`: the whole call, in ns per key; its parts: `bucketCounts` (per key),
  `bucketOffsets`+`bucketCursors` (per bucket, `1000` repetitions per timed unit), `bucketMaps`
  (per key) and the certificate check `Bucketed.mkLinear?` (per key);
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

/-! ### Input helpers (the only code that names the index array type) -/

abbrev Idx := Buffer UInt64

/-- The array `#[f 0, …, f (n - 1)]` (filled in place; no `push`). -/
def idxOfFn (n : Nat) (f : Nat → Nat) : Idx := Id.run do
  let mut a : Idx := Buffer.replicate n 0
  for i in [0:n] do
    a := a.set! i (f i).toUInt64
  return a

def idxSize (a : Idx) : Nat := a.size

def idxAt (a : Idx) (i : Nat) : Nat := (a.get! i).toNat

/-- Scrambled keys in `[0, nBuckets)`. -/
def mkKeys (n nBuckets : Nat) : Idx :=
  idxOfFn n fun i => (i * 2654435761) % nBuckets

/-- A permutation table of `n` entries (`i ↦ i * 2654435761 mod n`; a bijection when `n` is
coprime to `2654435761`, as for `n = 10⁶`; the lookup check does not depend on it). -/
def mkTable (n : Nat) : Idx :=
  idxOfFn n fun i => (i * 2654435761) % n

/-- The table of `mkTable n` as an `IndexArray` (`IndexArray.ofBuffer`, no copy). -/
def mkLookupTable (n : Nat) : Option (IndexArray n) :=
  let table := mkTable n
  if h : table.size = n then some (IndexArray.ofBuffer table h) else none

/-- `m + 1` CSR offsets over `n` values, `offsets[i] = i * n / m`, as an `IndexArray` (`none` if an offset is
above `n`, which it is not for `m > 0`). -/
def mkOffsets (m n : Nat) : Option (IndexArray (m + 1)) :=
  IndexArray.ofFn? (n + 1) fun i : Fin (m + 1) => i.1 * n / m

/-! ### Timed units -/

/-- A checksum of an optional bucketing: its sizes and one entry of each array. -/
def sumBucketed {nBuckets n : Nat} : Option (Bucketed nBuckets n) → Nat
  | some b => idxSize b.permutation + idxAt b.permutation (n / 2) + idxAt b.inverse (n / 3) +
      idxAt b.offsets nBuckets
  | none => 0

@[noinline] def bucketWhole (nBuckets : Nat) (keys : Idx) : IO Nat :=
  pure (sumBucketed (bucket? nBuckets keys))

@[noinline] def countsWork (nBuckets : Nat) (keys : Idx) : IO Nat :=
  let counts := bucketCounts nBuckets keys
  pure (idxSize counts + idxAt counts 7)

@[noinline] def offsetsCursorsWork (nBuckets reps : Nat) (counts : Idx) : IO Nat := do
  let mut acc := 0
  for _ in [0:reps] do
    let offsets := bucketOffsets nBuckets counts
    let cursors := bucketCursors nBuckets offsets
    acc := acc + idxAt offsets nBuckets + idxAt cursors (nBuckets / 2)
  pure acc

@[noinline] def mapsWork (keys cursors : Idx) : IO Nat :=
  let (permutation, inverse) := bucketMaps keys cursors
  pure (idxSize permutation + idxAt permutation 7 + idxAt inverse 11)

@[noinline] def linearWork (nBuckets : Nat) (keys permutation inverse offsets : Idx) : IO Nat :=
  pure (if (Bucketed.mkLinear? nBuckets (idxSize keys) keys permutation inverse offsets).isSome
    then 1 else 0)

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

def main : IO Unit := do
  let N := 1000000
  let nBuckets := 4096
  let M := 100000
  -- inputs
  let keys := mkKeys N nBuckets
  let counts := bucketCounts nBuckets keys
  let offsets := bucketOffsets nBuckets counts
  let cursors := bucketCursors nBuckets offsets
  let (permutation, inverse) := bucketMaps keys cursors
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
  let offsetsReps := 1000
  let rows : Array Row := #[
    ⟨"bucket? (whole)", "key", N, do return (← bucketWhole nBuckets keys).toFloat⟩,
    ⟨"bucketCounts", "key", N, do return (← countsWork nBuckets keys).toFloat⟩,
    ⟨"bucketOffsets+bucketCursors", "bucket", nBuckets * offsetsReps,
      do return (← offsetsCursorsWork nBuckets offsetsReps counts).toFloat⟩,
    ⟨"bucketMaps", "key", N, do return (← mapsWork keys cursors).toFloat⟩,
    ⟨"Bucketed.mkLinear?", "key", N,
      do return (← linearWork nBuckets keys permutation inverse offsets).toFloat⟩,
    ⟨"LookupMap.mk?", "entry", N, do return (← lookupWork N table).toFloat⟩,
    ⟨"Tensor.gather", "element", N, gatherWork xs map⟩,
    ⟨"Ragged.mk?", "offset", M + 1,
      do return (← raggedMkWork xs raggedOffsets).toFloat⟩,
    ⟨"Ragged pass (finish - start)", "segment", M, do return (← raggedPassWork ragged).toFloat⟩,
    ⟨"reference: FloatArray sum", "element", N, refWork ref⟩]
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

end Benchmarks.BucketBenchmark

def main : IO Unit := Benchmarks.BucketBenchmark.main
