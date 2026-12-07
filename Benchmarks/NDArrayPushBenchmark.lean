/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean.Tensor.NDArray
import NumLean.Scalar.Float64.Storage

/-!
`NDArray.push` against `ArrayType.push` on `Buffer Float` and `FloatArray.push`: build an array of
`N` elements by `N` pushes onto an empty array, so the growth of the storage is included.

For `N ∈ {10³, …, 10⁷}` every row does about 10⁷ pushes (`10⁷ / N` builds). Each trial times the
three methods one after the other, the order rotating from trial to trial, and the row reports the
best trial per method, in ns per push. `NDArray`/`Buffer` is the ratio of the two minima; if
`push` is amortised `O(1)` it stays near 1 at every `N`, and nothing grows with `N`. The result of
every build is consumed (size and last element), so the work is not optimised away.

Run it pinned to an idle odd P-core thread: `taskset -c 11 .lake/build/bin/ndArrayPushBenchmark`.
-/

open NumLean NumLean.Tensor

namespace Benchmarks.NDArrayPushBenchmark

/-- The last element of a packed array, or `0` if it is empty. -/
def lastBuf (xs : Buffer Float) : Float :=
  let n := ArrayType.size xs
  if h : 0 < n then ArrayType.get xs (n - 1) (by omega) else 0.0

def lastFA (xs : FloatArray) : Float :=
  if h : 0 < xs.size then xs.get (xs.size - 1) (by omega) else 0.0

def buildNDArray (n salt : Nat) : NDArray Float := Id.run do
  let mut xs : NDArray Float := NDArray.emptyWithCapacity 0
  for i in [0:n] do
    xs := xs.push (Float.ofNat (i + salt))
  return xs

def buildBuffer (n salt : Nat) : Buffer Float := Id.run do
  let mut xs : Buffer Float := ArrayType.emptyWithCapacity 0
  for i in [0:n] do
    xs := ArrayType.push xs (Float.ofNat (i + salt))
  return xs

def buildFloatArray (n salt : Nat) : FloatArray := Id.run do
  let mut xs : FloatArray := FloatArray.emptyWithCapacity 0
  for i in [0:n] do
    xs := xs.push (Float.ofNat (i + salt))
  return xs

/-- One timed unit of work per method: `reps` builds of `n` elements; returns a checksum. -/
def workPure (method : Nat) (n reps : Nat) (token : Nat) : Float := Id.run do
  let mut acc := 0.0
  for r in [0:reps] do
    let salt := token + r
    match method with
    | 0 =>
      let xs := buildNDArray n salt
      acc := acc + Float.ofNat xs.shape.numel + lastBuf (xs.data : Buffer Float)
    | 1 =>
      let xs := buildBuffer n salt
      acc := acc + Float.ofNat (ArrayType.size xs) + lastBuf xs
    | _ =>
      let xs := buildFloatArray n salt
      acc := acc + Float.ofNat xs.size + lastFA xs
  return acc

/-- Concatenate two arrays along the leading axis, if their shapes allow it. -/
def appendIfSame (xs ys : NDArray Float) : NDArray Float :=
  if h : xs.shape.SameExceptLeading ys.shape then xs.append ys h else xs

@[noinline] def appendWork (a b : NDArray Float) : IO Float :=
  let c := appendIfSame a b
  pure (Float.ofNat c.shape.numel + lastBuf (c.data : Buffer Float))

/-- Best of several `NDArray.append` calls on two arrays of `n` elements (the first is shared, so
the storage is copied once into the result), in ns per result element. -/
def appendRow (n : Nat) : IO Unit := do
  let a := buildNDArray n 1
  let b := buildNDArray n 2
  let mut best := 0
  let mut guardSum := 0.0
  for t in [0:8] do
    let t0 ← IO.monoNanosNow
    let g ← appendWork a b
    guardSum := guardSum + g
    let t1 ← IO.monoNanosNow
    if t == 0 || t1 - t0 < best then best := t1 - t0
  IO.println s!"append of two N={n} arrays: {Float.ofNat best / Float.ofNat (2 * n)} ns/element  \
    (checksum {guardSum})"

/-- The same, as an `IO` action behind `noinline`: the pure computation cannot be moved out of the
timed region (it runs when the action runs, ordered by the world token). -/
@[noinline] def work (method : Nat) (n reps token : Nat) : IO Float :=
  pure (workPure method n reps token)

def methodNames : Array String := #["NDArray.push", "Buffer Float push", "FloatArray.push"]

def trials : Nat := 8

def row (n : Nat) : IO Unit := do
  let reps := max 1 (10000000 / n)
  let pushes := Float.ofNat (reps * n)
  let mut best : Array Nat := #[0, 0, 0]
  let mut guardSum := 0.0
  -- warm-up
  for m in [0:3] do
    guardSum := guardSum + (← work m n 1 0)
  for t in [0:trials] do
    for k in [0:3] do
      let m := (k + t) % 3
      let token ← IO.monoMsNow
      let t0 ← IO.monoNanosNow
      let g ← work m n reps token
      guardSum := guardSum + g
      let t1 ← IO.monoNanosNow
      let dt := t1 - t0
      if t == 0 || dt < best[m]! then best := best.set! m dt
  let nsPer (m : Nat) : Float := Float.ofNat best[m]! / pushes
  IO.println s!"N={n} reps={reps}  NDArray {nsPer 0} ns/push  Buffer {nsPer 1} ns/push  \
    FloatArray {nsPer 2} ns/push  NDArray/Buffer {nsPer 0 / nsPer 1}  \
    NDArray/FloatArray {nsPer 0 / nsPer 2}  (checksum {guardSum})"

def main : IO Unit := do
  IO.println "push loops, best of trials, ns per push (rows alternate the three methods)"
  for n in [1000, 10000, 100000, 1000000, 10000000] do
    row n
  appendRow 1000000

end Benchmarks.NDArrayPushBenchmark

def main : IO Unit := Benchmarks.NDArrayPushBenchmark.main
