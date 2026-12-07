/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
Loops over short rows of a `Buffer Float`: `for_all_fast` / `for_all` over `lo...hi` with run-time
bounds, against a hand-written tail-recursive loop.

`foldRcoNativeLoop` is specialised on the unpacked bounds. The grid is `rows × w` cells (about 10⁶ cells per pass,
`rows = 10⁶ / w`), `w ∈ {8, 16, 128}`, and each row `r` is the range `r * w ... r * w + w`. The
width is a run-time value (a command-line argument, default list `8 16 128`) read through a
`@[noinline]` pass function, so `lo...hi` is never a closed term that the compiler would turn into a
static object; the range is built at every row, as in real row-by-row kernels.

Variants (every row of the table is in ns per cell; the best of `trials` trials):
* (a) `for_all_fast h : i in lo...hi` over `Std.Rco USize`, one `Float` accumulator (sum of the `x`
  entries, read with `Buffer.uget`; the bound comes from `h` and one scalar check per row);
* (b) the same with a second `Buffer Float` updated in place (`uset`) next to the accumulator, i.e.
  the `MProd` path of the loop (the index check of `ys` is a scalar test per cell, because the
  buffer is loop state);
* (c)/(d) the bodies of (a)/(b) under `for_all`;
* (e)/(f) the bodies of (a)/(b) under `for_all_fast` over `Std.Rco UInt64`;
* reference: a tail-recursive loop with `upper : USize` as a parameter (LeanAMR's `Flat.loop`) with
  the bodies of (a) and (b).

The (b)-type rows return the buffer only; the row sum is stored in `ys[lo]` after the loop (a
returned `Float × Buffer Float` would add two allocations per row to every variant alike and hide
the difference at `w = 8`).

Each trial times every variant together with its reference alternately (`base` first in even trials,
the reference first in odd ones, the `timePair` scheme of `Benchmarks/ForAllBenchmark.lean`), on the
nanosecond clock; the best of the trials is reported. Every result is consumed: the sums of the
sum rows and a sum of the stored row sums of the `ys` buffers go into the checksum column. Inputs are built outside the timed region.

Run it pinned to an idle odd P-core thread:
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/shortRowBenchmark [trials [w …]]`
(default: 16 trials, `w = 8 16 128`).
-/

open NumLean

namespace Benchmarks.ShortRowBenchmark

/-- Cells per pass (about; `rows * w`). -/
def cells : Nat := 1000000

def makeBuffer (n : Nat) : Buffer Float :=
  Buffer.ofFn n fun i => Float.ofNat ((i.1 * 17 + 13) % 1024) / 1024.0

/-- The starting accumulator of the (b)-type rows: a constant read from memory, the same in every
variant and the reference (`0.0` written inline is converted from its `OfScientific` form at each
use). -/
@[noinline] def zeroF : Float := 0.0

/-! ### Loops over `Std.Rco USize` and `Std.Rco UInt64` -/

set_option backward.do.legacy false

/-- (a) `for_all_fast` over `Std.Rco USize`, one accumulator. -/
@[noinline] def rowFast (xs : Buffer Float) (lo hi : USize) (acc0 : Float) : Float := Id.run do
  let mut acc := acc0
  if hb : hi.toNat ≤ xs.size then
    for_all_fast h : i in lo...hi do
      acc := acc + xs.uget i (by have h2 : i < hi := h.2; have := USize.lt_iff_toNat_lt.mp h2; omega)
  return acc

/-- (b) `for_all_fast` over `Std.Rco USize`, accumulator and `ys` as loop state. -/
@[noinline] def rowFastB (xs ys0 : Buffer Float) (lo hi : USize) : Buffer Float := Id.run do
  let mut acc := zeroF
  let mut ys := ys0
  if hb : hi.toNat ≤ xs.size then
    for_all_fast h : i in lo...hi do
      let x := xs.uget i (by have h2 : i < hi := h.2; have := USize.lt_iff_toNat_lt.mp h2; omega)
      acc := acc + x
      if hy : i.toNat < ys.size then
        ys := ys.uset i (x + x) hy
  return ys.set! lo.toNat acc

/-- (c) the body of (a) under `for_all`. -/
@[noinline] def rowAll (xs : Buffer Float) (lo hi : USize) (acc0 : Float) : Float := Id.run do
  let mut acc := acc0
  if hb : hi.toNat ≤ xs.size then
    for_all h : i in lo...hi do
      acc := acc + xs.uget i (by have h2 : i < hi := h.2; have := USize.lt_iff_toNat_lt.mp h2; omega)
  return acc

/-- (d) the body of (b) under `for_all`. -/
@[noinline] def rowAllB (xs ys0 : Buffer Float) (lo hi : USize) : Buffer Float := Id.run do
  let mut acc := zeroF
  let mut ys := ys0
  if hb : hi.toNat ≤ xs.size then
    for_all h : i in lo...hi do
      let x := xs.uget i (by have h2 : i < hi := h.2; have := USize.lt_iff_toNat_lt.mp h2; omega)
      acc := acc + x
      if hy : i.toNat < ys.size then
        ys := ys.uset i (x + x) hy
  return ys.set! lo.toNat acc

theorem toNat_toUSize_lt {i : UInt64} {n : Nat} (hi : i.toNat < n) (hn : n < USize.size) :
    i.toUSize.toNat = i.toNat := by
  rw [UInt64.toNat_toUSize]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hi hn)

/-- (e) the body of (a) under `for_all_fast` over `Std.Rco UInt64`. -/
@[noinline] def rowFast64 (xs : Buffer Float) (lo hi : UInt64) (acc0 : Float) : Float := Id.run do
  let mut acc := acc0
  if hb : hi.toNat ≤ xs.size ∧ xs.size < USize.size then
    for_all_fast h : i in lo...hi do
      have hi' : i.toNat < hi.toNat := UInt64.lt_iff_toNat_lt.mp h.2
      acc := acc + xs.uget i.toUSize (by
        rw [toNat_toUSize_lt (n := xs.size) (by omega) hb.2]; omega)
  return acc

/-- (f) the body of (b) under `for_all_fast` over `Std.Rco UInt64`. -/
@[noinline] def rowFast64B (xs ys0 : Buffer Float) (lo hi : UInt64) : Buffer Float := Id.run do
  let mut acc := zeroF
  let mut ys := ys0
  if hb : hi.toNat ≤ xs.size ∧ xs.size < USize.size then
    for_all_fast h : i in lo...hi do
      have hi' : i.toNat < hi.toNat := UInt64.lt_iff_toNat_lt.mp h.2
      let x := xs.uget i.toUSize (by
        rw [toNat_toUSize_lt (n := xs.size) (by omega) hb.2]; omega)
      acc := acc + x
      if hy : i.toUSize.toNat < ys.size then
        ys := ys.uset i.toUSize (x + x) hy
  return ys.set! lo.toNat acc

/-- Reference for (a), (c), (e): tail recursion with `upper : USize` a parameter. -/
partial def refLoop (xs : Buffer Float) (upper : USize) (hup : upper.toNat ≤ xs.size)
    (i : USize) (acc : Float) : Float :=
  if h : i < upper then
    refLoop xs upper hup (i + 1)
      (acc + xs.uget i (by have := USize.lt_iff_toNat_lt.mp h; omega))
  else acc

@[noinline] def rowRef (xs : Buffer Float) (lo hi : USize) (acc0 : Float) : Float :=
  if hb : hi.toNat ≤ xs.size then refLoop xs hi hb lo acc0 else acc0

/-- Reference for (b), (d), (f). -/
partial def refLoopB (xs : Buffer Float) (upper : USize) (hup : upper.toNat ≤ xs.size)
    (lo i : USize) (acc : Float) (ys : Buffer Float) : Buffer Float :=
  if h : i < upper then
    let x := xs.uget i (by have := USize.lt_iff_toNat_lt.mp h; omega)
    if hy : i.toNat < ys.size then
      refLoopB xs upper hup lo (i + 1) (acc + x) (ys.uset i (x + x) hy)
    else
      refLoopB xs upper hup lo (i + 1) (acc + x) ys
  else ys.set! lo.toNat acc

@[noinline] def rowRefB (xs ys : Buffer Float) (lo hi : USize) : Buffer Float :=
  if hb : hi.toNat ≤ xs.size then refLoopB xs hi hb lo lo zeroF ys else ys

/-! ### Passes over the grid (the width `w` is a run-time argument)

The row function is a constant argument of the `@[specialize]` sweep, so each pass calls its row
function directly. -/

@[specialize] partial def sweepSum (row : Buffer Float → USize → USize → Float → Float)
    (xs : Buffer Float) (w rows r : USize) (acc : Float) : Float :=
  if r < rows then
    let lo := r * w
    sweepSum row xs w rows (r + 1) (row xs lo (lo + w) acc)
  else acc

@[specialize] partial def sweepSum64 (row : Buffer Float → UInt64 → UInt64 → Float → Float)
    (xs : Buffer Float) (w rows r : UInt64) (acc : Float) : Float :=
  if r < rows then
    let lo := r * w
    sweepSum64 row xs w rows (r + 1) (row xs lo (lo + w) acc)
  else acc

@[specialize] partial def sweepBuf (row : Buffer Float → Buffer Float → USize → USize → Buffer Float)
    (xs : Buffer Float) (w rows r : USize) (ys : Buffer Float) : Buffer Float :=
  if r < rows then
    let lo := r * w
    sweepBuf row xs w rows (r + 1) (row xs ys lo (lo + w))
  else ys

@[specialize] partial def sweepBuf64
    (row : Buffer Float → Buffer Float → UInt64 → UInt64 → Buffer Float)
    (xs : Buffer Float) (w rows r : UInt64) (ys : Buffer Float) : Buffer Float :=
  if r < rows then
    let lo := r * w
    sweepBuf64 row xs w rows (r + 1) (row xs ys lo (lo + w))
  else ys

@[noinline] def passFast (xs : Buffer Float) (w rows : USize) (seed : Float) : Float :=
  sweepSum rowFast xs w rows 0 seed
@[noinline] def passAll (xs : Buffer Float) (w rows : USize) (seed : Float) : Float :=
  sweepSum rowAll xs w rows 0 seed
@[noinline] def passFast64 (xs : Buffer Float) (w rows : UInt64) (seed : Float) : Float :=
  sweepSum64 rowFast64 xs w rows 0 seed
@[noinline] def passRef (xs : Buffer Float) (w rows : USize) (seed : Float) : Float :=
  sweepSum rowRef xs w rows 0 seed

@[noinline] def passFastB (xs ys : Buffer Float) (w rows : USize) : Buffer Float :=
  sweepBuf rowFastB xs w rows 0 ys
@[noinline] def passAllB (xs ys : Buffer Float) (w rows : USize) : Buffer Float :=
  sweepBuf rowAllB xs w rows 0 ys
@[noinline] def passFast64B (xs ys : Buffer Float) (w rows : UInt64) : Buffer Float :=
  sweepBuf64 rowFast64B xs w rows 0 ys
@[noinline] def passRefB (xs ys : Buffer Float) (w rows : USize) : Buffer Float :=
  sweepBuf rowRefB xs w rows 0 ys

/-! ### Timing -/

/-- Everything a result is reduced to, so that it is consumed: the sum of the row sums and the
checksum of the first and last entries of `ys`. -/
def consumeBuf (ys : Buffer Float) (w rows : Nat) : Float := Id.run do
  let mut s := 0.0
  for r in [0:rows] do
    s := s + ys.getD (r * w) 0.0
  return s + ys.getD 1 0.0 + ys.getD (rows * w - 1) 0.0

structure Cell where
  name : String
  w : Nat
  nsVariant : Float
  nsRef : Float
  check : Float

def bestOf (best : Nat) (t : Nat) : Nat := if best == 0 || t < best then t else best

/-- Times `variant` and `ref` (a pass over the grid returning a checksum, given the trial token)
alternately, `trials` times each after one warm-up each; the best of the trials, ns per cell. -/
def timePair (name : String) (w cells trials : Nat) (variant ref : Nat → IO Float) : IO Cell := do
  let mut chk ← variant 0
  chk := chk + (← ref 0)
  let mut bestV := 0
  let mut bestR := 0
  for trial in [0:trials] do
    if trial % 2 == 0 then
      let t0 ← IO.monoNanosNow
      let a ← variant (trial + 1)
      let t1 ← IO.monoNanosNow
      let b ← ref (trial + 1)
      let t2 ← IO.monoNanosNow
      chk := chk + a + b
      bestV := bestOf bestV (t1 - t0)
      bestR := bestOf bestR (t2 - t1)
    else
      let t0 ← IO.monoNanosNow
      let b ← ref (trial + 1)
      let t1 ← IO.monoNanosNow
      let a ← variant (trial + 1)
      let t2 ← IO.monoNanosNow
      chk := chk + a + b
      bestR := bestOf bestR (t1 - t0)
      bestV := bestOf bestV (t2 - t1)
  let per (ns : Nat) : Float := Float.ofNat ns / Float.ofNat cells
  return { name, w, nsVariant := per bestV, nsRef := per bestR, check := chk }

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

def fmt (x : Float) : String :=
  let t := (x * 100.0).round.toUInt64.toNat
  s!"{t / 100}.{if t % 100 < 10 then "0" else ""}{t % 100}"

def printCell (c : Cell) : IO Unit :=
  IO.println s!"{padRight 40 c.name}{padRight 6 (toString c.w)}{padRight 12 (fmt c.nsVariant)}{padRight 12 (fmt c.nsRef)}{padRight 10 (fmt (c.nsVariant / c.nsRef))}{c.check}"

/-- One width `w`: all variants against their references. -/
def runWidth (trials w : Nat) (xs : Buffer Float) (ys0 ys1 : Buffer Float) : IO Unit := do
  let rows := cells / w
  let n := rows * w
  let tok (t : Nat) : Float := Float.ofNat (t % 7) * 0.000001
  let sumRow (name : String) (variant : Buffer Float → Nat → Float) : IO Unit := do
    printCell (← timePair name w n trials (fun t => pure (variant xs t))
      (fun t => pure (passRef xs w.toUSize rows.toUSize (tok t))))
  sumRow "(a) for_all_fast USize, 1 acc" fun xs t => passFast xs w.toUSize rows.toUSize (tok t)
  sumRow "(c) for_all USize, 1 acc" fun xs t => passAll xs w.toUSize rows.toUSize (tok t)
  sumRow "(e) for_all_fast UInt64, 1 acc" fun xs t =>
    passFast64 xs w.toUInt64 rows.toUInt64 (tok t)
  let bufRow (name : String) (variant : Buffer Float → Buffer Float) : IO Unit := do
    let a ← IO.mkRef ys0
    let b ← IO.mkRef ys1
    let c ← timePair name w n trials
      (fun t => do a.modify variant; pure (consumeBuf (← a.get) w rows + tok t))
      (fun t => do
        b.modify fun ys => passRefB xs ys w.toUSize rows.toUSize
        pure (consumeBuf (← b.get) w rows + tok t))
    printCell c
  bufRow "(b) for_all_fast USize, acc + ys" fun ys => passFastB xs ys w.toUSize rows.toUSize
  bufRow "(d) for_all USize, acc + ys" fun ys => passAllB xs ys w.toUSize rows.toUSize
  bufRow "(f) for_all_fast UInt64, acc + ys" fun ys =>
    passFast64B xs ys w.toUInt64 rows.toUInt64

def run (args : List String) : IO Unit := do
  let trials := (args.head?.bind String.toNat?).getD 16
  let widths := match args.drop 1 |>.filterMap String.toNat? with
    | [] => [8, 16, 128]
    | ws => ws
  IO.println s!"short-row loops over a Buffer Float, ~{cells} cells per pass, best of {trials} trials"
  IO.println s!"{padRight 40 "variant"}{padRight 6 "w"}{padRight 12 "ns/cell"}{padRight 12 "ref ns/cell"}{padRight 10 "ratio"}checksum"
  IO.println (String.ofList (List.replicate 90 '-'))
  let xs := makeBuffer cells
  for w in widths do
    runWidth trials w xs (Buffer.replicate cells 0.0) (Buffer.replicate cells 0.0)

end Benchmarks.ShortRowBenchmark

def main (args : List String) : IO Unit :=
  Benchmarks.ShortRowBenchmark.run args
