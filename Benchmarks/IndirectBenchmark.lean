/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# Benchmark of the kernels that read or write through a table of indices, against C loops

The gather `xs[idx[k]]`, the scatter-add of values at the positions `idx[k]`, the bucketing of keys and the radix sort
of keys, each with the index table or the keys in 32-bit and in 64-bit words (8 kernels), against the plain C loops of
`Benchmarks/CBaseline/indirect.c`, which builds the same tables from the same generators. The budget is in
`Benchmarks/CBaseline/indirect.budget`.

All tables have `N = 2^20` entries (`--quick`: `2^14`), drawn by xorshift64 (`nextRand` of `FmaBenchmark`); a draw
`s` becomes `(s >>> 11) / 2^53 ∈ [0, 1)` for a value and `s >>> 32` for a key. The C side has the same constants and
the same order of draws.

* the positions of the gather and of the scatter-add: `(s >>> 32) % N`, below `N` (a table that is not a
  permutation, so the scatter-add has repeated positions);
* the values of the source and of the scatter-add: `2 u - 1`;
* the keys of the sort: `s >>> 32`, below `2^32` (the bound of both widths, so that the sort has two passes of
  16 bits); the keys of the bucketing: those keys modulo `4096`, the number of buckets.

## Measurements

Kernel names and what they time, `n` being `N` (the number of entries, keys or positions) for all:

* `gather_u32`, `gather_u64`: `Tensor.gather xs map`, `map` a `LookupMap` whose table is an `IndexArray` of 32-bit words
  (`IndexArray.ofFn` with a bound `2^31`), resp. of 64-bit words (`IndexArray.ofBuffer` of a `Buffer UInt64`);
* `scatterAdd_u32`, `scatterAdd_u64`: `Tensor.scatterAdd (Tensor.replicate 0) map src`, the scatter-add of `N` values
  at the positions of the lookup map of 32-bit, resp. 64-bit words, into a tensor of zeros;
* `bucket_u32`, `bucket_u64`: `Tensor.bucket?` of the keys in a `Buffer UInt32`, resp. a `Buffer UInt64`, wrapped by
  `IndexArray.ofBuffer` (no copy);
* `radixSort_u32`, `radixSort_u64`: `Tensor.radixSort?` of the keys in a `Buffer UInt32`, resp. a `Buffer UInt64`,
  wrapped by `IndexArray.ofBuffer`.

Each has one untimed pass (token 0), then `runs` timed passes of a `@[noinline]` function that computes the whole
result and returns a checksum (a few entries of the result, one of them chosen by the token), so that nothing is
hoisted out of the timing loop or shared between passes. The inputs are built before the timing. The line is
`kernel n ns_per_op`, with `ns_per_op` the minimum over the passes of the time of one pass divided by `n` (the line
format of `scripts/c_baseline.sh`), on stdout with `--lines`; the checksum of the last pass goes to stderr as
`guard <kernel> <value>`, equal to the C side's (the bits of a float). Everything else goes to stderr.

## Usage

`indirectBenchmark [--lines] [--quick] [runs]`; `runs` defaults to 10. Run through `scripts/bench_indirect.sh` on an
idle machine.

Only the input helpers (`mkMap32`, `mkMap64`) and the consumers of the results
(`permutationAt`, `lookupAt`) name the index storage, so changing it changes only them.
-/

open NumLean NumLean.Tensor

namespace Benchmarks.IndirectBenchmark

/-- The xorshift64 step of `FmaBenchmark`. -/
@[inline] def nextRand (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- The draw `s` as a number in `[0, 1)`, exactly: `(s >>> 11) / 2^53`. -/
@[inline] def unit (s : UInt64) : Float := (s >>> 11).toFloat / 9007199254740992.0

/-- The seeds of the streams: the positions, the values, the keys. -/
def seedPositions : UInt64 := 88172645463325252
def seedValues : UInt64 := 0x9E3779B97F4A7C15
def seedKeys : UInt64 := 0xD1B54A32D192ED03

/-- The number of buckets of the bucketing, and the bound of the keys of the sort. -/
def nBuckets : Nat := 4096
def keyBound : Nat := 2 ^ 32

/-- The tables of one size, as the C side builds them. -/
structure Raw where
  n : Nat
  /-- The positions below `n`, at 32 and at 64 bits. -/
  positions32 : Buffer UInt32
  positions64 : Buffer UInt64
  /-- The values of the source of the gather and of the scatter-add. -/
  values : Buffer Float64
  /-- The keys of the sort below `2^32`, at 32 and at 64 bits, and the keys of the bucketing. -/
  keys32 : Buffer UInt32
  keys64 : Buffer UInt64
  bucketKeys : Buffer UInt64
  bucketKeys32 : Buffer UInt32

/-- The tables of size `n`. -/
def Raw.make (n : Nat) : Raw := Id.run do
  let mut p32 : Buffer UInt32 := Buffer.emptyWithCapacity n
  let mut p64 : Buffer UInt64 := Buffer.emptyWithCapacity n
  let mut vs : Buffer Float64 := Buffer.emptyWithCapacity n
  let mut k32 : Buffer UInt32 := Buffer.emptyWithCapacity n
  let mut k64 : Buffer UInt64 := Buffer.emptyWithCapacity n
  let mut bk : Buffer UInt64 := Buffer.emptyWithCapacity n
  let mut bk32 : Buffer UInt32 := Buffer.emptyWithCapacity n
  let mut sp := seedPositions
  let mut sv := seedValues
  let mut sk := seedKeys
  for _ in [0:n] do
    sp := nextRand sp
    sv := nextRand sv
    sk := nextRand sk
    let pos := (sp >>> 32) % n.toUInt64
    let key := sk >>> 32
    p32 := p32.push pos.toUInt32
    p64 := p64.push pos
    vs := vs.push (2.0 * unit sv - 1.0)
    k32 := k32.push key.toUInt32
    k64 := k64.push key
    bk := bk.push (key % nBuckets.toUInt64)
    bk32 := bk32.push (key % nBuckets.toUInt64).toUInt32
  return { n, positions32 := p32, positions64 := p64, values := vs, keys32 := k32, keys64 := k64,
           bucketKeys := bk, bucketKeys32 := bk32 }

/-! ### Input helpers and consumers of the results (the only code that names the index storage) -/

/-- The positions as a lookup map from `n` to `n` entries whose table has 32-bit words (the storage `IndexArray.ofFn`
chooses from the bound `2^31`), checked to be below `n`. -/
def mkMap32 (r : Raw) : IO (LookupMap r.n r.n) := do
  match IndexArray.ofFn? (2 ^ 31) (fun i : Fin r.n => (r.positions32.get! i.1).toNat) with
  | some idx =>
    match LookupMap.mk? r.n idx with
    | some map => pure map
    | none => throw <| IO.userError "indirect bench: a position is out of range"
  | none => throw <| IO.userError "indirect bench: a position does not fit 32 bits"

/-- The positions as a lookup map from `n` to `n` entries whose table has 64-bit words (`IndexArray.ofBuffer`, no
copy), checked to be below `n`. -/
def mkMap64 (r : Raw) : IO (LookupMap r.n r.n) := do
  if hs : r.positions64.size = r.n then
    match LookupMap.mk? r.n (IndexArray.ofBuffer r.positions64 hs) with
    | some map => pure map
    | none => throw <| IO.userError "indirect bench: a position is out of range"
  else throw <| IO.userError "indirect bench: the positions have the wrong size"

/-- Entry `i` of the permutation of a bucketing, as a number (`0` out of range). -/
def permutationAt {nBuckets n : Nat} (b : Bucketed nBuckets n) (i : Nat) : Nat :=
  if h : i < n then b.permutation[(⟨i, h⟩ : Fin n)] else 0

/-- Entry `i` of a lookup map, as a number (`0` out of range). -/
def lookupAt {n : Nat} (map : LookupMap n n) (i : Nat) : Nat :=
  if h : i < n then (map.get ⟨i, h⟩).1 else 0

/-! ### Timed units -/

/-- A checksum of a vector: three entries, one of them chosen by the token `t`. -/
def checksum {m : Nat} (ys : Float^[m]) (t : Nat) : Float :=
  if h : 0 < m then
    ys[(⟨t % m, Nat.mod_lt _ h⟩ : Fin m)] + ys[(⟨m / 2, Nat.div_lt_self h (by omega)⟩ : Fin m)] +
      ys[(⟨m - 1, by omega⟩ : Fin m)]
  else 0.0

@[noinline] def gather {n m : Nat} (xs : Float^[n]) (map : LookupMap m n) (t : Nat) : IO Float :=
  pure (checksum (Tensor.gather xs map) t)

@[noinline] def scatterAdd {n : Nat} (map : LookupMap n n) (src : Float^[n]) (t : Nat) : IO Float :=
  pure (checksum (Tensor.scatterAdd (Tensor.replicate 0.0) map src) t)

@[noinline] def bucketU64 (keys : Buffer UInt64) (t : Nat) : IO Float :=
  match Tensor.bucket? nBuckets (IndexArray.ofBuffer keys rfl) with
  | some b => pure (Float.ofNat (permutationAt b (t % keys.size) + permutationAt b (keys.size / 2)))
  | none => throw <| IO.userError "indirect bench: bucket? rejected the keys"

@[noinline] def bucketU32 (keys : Buffer UInt32) (t : Nat) : IO Float :=
  match Tensor.bucket? nBuckets (IndexArray.ofBuffer keys rfl) with
  | some b => pure (Float.ofNat (permutationAt b (t % keys.size) + permutationAt b (keys.size / 2)))
  | none => throw <| IO.userError "indirect bench: bucket? rejected the keys"

@[noinline] def radixSortU64 (keys : Buffer UInt64) (t : Nat) : IO Float :=
  match Tensor.radixSort? keyBound (IndexArray.ofBuffer keys rfl) with
  | some p => pure (Float.ofNat (lookupAt p (t % keys.size) + lookupAt p (keys.size / 2)))
  | none => throw <| IO.userError "indirect bench: radixSort? rejected the keys"

@[noinline] def radixSortU32 (keys : Buffer UInt32) (t : Nat) : IO Float :=
  match Tensor.radixSort? keyBound (IndexArray.ofBuffer keys rfl) with
  | some p => pure (Float.ofNat (lookupAt p (t % keys.size) + lookupAt p (keys.size / 2)))
  | none => throw <| IO.userError "indirect bench: radixSort? rejected the keys"

/-! ### Harness -/

/-- One kernel: its name and a pass with the token. -/
structure Row where
  name : String
  pass : Nat → IO Float

/-- The first pass with token 0, then `runs` timed passes with tokens `1 … runs`. The line
`name n ns_per_op` goes to stdout with `lines`, the minimum over the passes of the time of a pass divided by `n`; the
checksum of the last pass goes to stderr. -/
def measure (lines : Bool) (n runs : Nat) (row : Row) : IO Unit := do
  let mut guard ← row.pass 0
  let mut best : Nat := 0
  for run in [0:runs] do
    let t0 ← IO.monoNanosNow
    let g ← row.pass (run + 1)
    let t1 ← IO.monoNanosNow
    guard := g
    if run == 0 || t1 - t0 < best then best := t1 - t0
  let ns := Float.ofNat best / Float.ofNat n
  IO.eprintln s!"guard {row.name} {guard.toBits}"
  IO.eprintln s!"{row.name}: n = {n}, {ns} ns per entry"
  if lines then IO.println s!"{row.name} {n} {ns}"

def run (args : List String) : IO Unit := do
  let lines := args.contains "--lines"
  let quick := args.contains "--quick"
  let runs := ((args.filter fun a => a.all Char.isDigit && !a.isEmpty).head?.getD "10").toNat!
  let n := if quick then 2 ^ 14 else 2 ^ 20
  let r := Raw.make n
  let xs : Float^[n] := Tensor.ofFn fun i : Fin n => r.values.get! i.1
  let vs : Float^[n] := Tensor.ofFn fun i : Fin n => r.values.get! ((i.1 + n / 2) % n)
  let map32 ← mkMap32 r
  let map64 ← mkMap64 r
  let rows : Array Row := #[
    ⟨"gather_u32", gather xs map32⟩,
    ⟨"gather_u64", gather xs map64⟩,
    ⟨"scatterAdd_u32", scatterAdd map32 vs⟩,
    ⟨"scatterAdd_u64", scatterAdd map64 vs⟩,
    ⟨"bucket_u32", bucketU32 r.bucketKeys32⟩,
    ⟨"bucket_u64", bucketU64 r.bucketKeys⟩,
    ⟨"radixSort_u32", radixSortU32 r.keys32⟩,
    ⟨"radixSort_u64", radixSortU64 r.keys64⟩]
  for row in rows do
    measure lines n runs row

end Benchmarks.IndirectBenchmark

def main (args : List String) : IO Unit := Benchmarks.IndirectBenchmark.run args
