/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
`ArrayType.push` of `N` `UInt64` into a `Buffer UInt64`, with and without `ArrayType.reserve`:

* (a) from `emptyWithCapacity 0`, no reserve;
* (b) from the same buffer after `reserve xs N`;
* (c) from `emptyWithCapacity N` (the ideal);
* (d) from an exclusive buffer already holding `min 10⁵ (N/2)` elements, reserved to `N`, then
  filled (only the reserve and the remaining pushes are timed).

Every row does about 10⁷ pushes (`10⁷ / N` builds). Each trial times the four methods one after the
other, the order rotating from trial to trial; a row reports the best of 8 trials per method, in ns
per push (for (d), per push after the base). Every built buffer is consumed (size and last element).

Run it pinned to an idle odd P-core thread: `taskset -c 11 .lake/build/bin/reserveBenchmark`.
-/

open NumLean

namespace Benchmarks.ReserveBenchmark

def lastBuf (xs : Buffer UInt64) : UInt64 :=
  let n := ArrayType.size xs
  if h : 0 < n then ArrayType.get xs (n - 1) (by omega) else 0

def fill (xs : Buffer UInt64) (from' n salt : Nat) : Buffer UInt64 := Id.run do
  let mut xs := xs
  for i in [from':n] do
    xs := ArrayType.push xs (UInt64.ofNat (i + salt))
  return xs

def buildA (n salt : Nat) : Buffer UInt64 := fill (ArrayType.emptyWithCapacity 0) 0 n salt

def buildB (n salt : Nat) : Buffer UInt64 :=
  fill (ArrayType.reserve (ArrayType.emptyWithCapacity 0 : Buffer UInt64) n) 0 n salt

def buildC (n salt : Nat) : Buffer UInt64 := fill (ArrayType.emptyWithCapacity n) 0 n salt

def baseSize (n : Nat) : Nat := min 100000 (n / 2)

def buildBase (n salt : Nat) : Buffer UInt64 := fill (ArrayType.emptyWithCapacity 0) 0 (baseSize n) salt

def finishD (xs : Buffer UInt64) (n salt : Nat) : Buffer UInt64 :=
  fill (ArrayType.reserve xs n) (baseSize n) n salt

@[noinline] def checksum (xs : Buffer UInt64) : IO UInt64 :=
  pure (UInt64.ofNat (ArrayType.size xs) + lastBuf xs)

/-- `reps` builds by method `m`; returns the checksum and the nanoseconds spent in the timed part
(the whole build for (a)–(c), the reserve and the remaining pushes for (d)). -/
@[noinline] def work (m n reps token : Nat) : IO (UInt64 × Nat) := do
  let mut acc : UInt64 := 0
  let mut ns := 0
  for r in [0:reps] do
    let salt := token + r
    match m with
    | 3 =>
      let base := buildBase n salt
      let b ← checksum base -- forces the base before the clock starts; `base` stays live
      let t0 ← IO.monoNanosNow
      let xs := finishD base n salt
      let c ← checksum xs
      let t1 ← IO.monoNanosNow
      acc := acc + b + c
      ns := ns + (t1 - t0)
    | _ =>
      let t0 ← IO.monoNanosNow
      let xs := match m with
        | 0 => buildA n salt
        | 1 => buildB n salt
        | _ => buildC n salt
      let c ← checksum xs
      let t1 ← IO.monoNanosNow
      acc := acc + c
      ns := ns + (t1 - t0)
  return (acc, ns)

def methodNames : Array String := #["(a) no reserve", "(b) reserve N", "(c) capacity N", "(d) 1e5 + reserve"]

def trials : Nat := 8

def row (n : Nat) : IO Unit := do
  let reps := max 1 (10000000 / n)
  let pushes (m : Nat) : Float :=
    Float.ofNat (reps * (if m == 3 then n - baseSize n else n))
  let mut best : Array Nat := #[0, 0, 0, 0]
  let mut guardSum : UInt64 := 0
  for m in [0:4] do
    guardSum := guardSum + (← work m n 1 0).1
  for t in [0:trials] do
    for k in [0:4] do
      let m := (k + t) % 4
      let token ← IO.monoMsNow
      let (g, dt) ← work m n reps token
      guardSum := guardSum + g
      if t == 0 || dt < best[m]! then best := best.set! m dt
  let nsPer (m : Nat) : Float := Float.ofNat best[m]! / pushes m
  IO.println s!"N={n} reps={reps}  (a) {nsPer 0}  (b) {nsPer 1}  (c) {nsPer 2}  (d) {nsPer 3} \
    ns/push  b/a {nsPer 1 / nsPer 0}  b/c {nsPer 1 / nsPer 2}  (checksum {guardSum})"

def main : IO Unit := do
  IO.println "Buffer UInt64 push loops, best of trials, ns per push; (a) no reserve, \
    (b) reserve N, (c) emptyWithCapacity N, (d) 1e5 elements then reserve N"
  for n in [100000, 1000000, 10000000] do
    row n

end Benchmarks.ReserveBenchmark

def main : IO Unit := Benchmarks.ReserveBenchmark.main
