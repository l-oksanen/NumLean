/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# Generic scalar comparison benchmark

Times comparisons `≤`, `<`, `==` and the arithmetic/elementary-function projections on a generic
scalar `R` with `[ROps R]`, specialized at `R = Float`, against hand-written `Float` loops.
Before the fix every generic `a ≤ b` at `Float` boxed both operands and called the generic
`ROps.instDecidableLE` closure.

Values are generated in the loop (`x := x + dx`) so that no storage format influences the result;
the `Tensor` rows read from a `Float^[n]` (packed `Buffer Float`) instead; the `FloatArray` row is the baseline.
Sizes come from the command line so nothing is constant-folded.

Run with `lake exe scalarCompareBenchmark [n] [reps]`.
-/

open NumLean

namespace Benchmarks.ScalarCompareBenchmark

/-- Number of `x₀ + i * dx` (`i < n`) with `x ≤ t`, generic scalar. -/
def countLe {R : Type} [ROps R] (n : Nat) (x0 dx t : R) : Nat := Id.run do
  let mut c := 0
  let mut x := x0
  for _ in [0:n] do
    if x ≤ t then c := c + 1
    x := x + dx
  return c

/-- `countLe` on `Float`. -/
def countLeFloat (n : Nat) (x0 dx t : Float) : Nat := Id.run do
  let mut c := 0
  let mut x := x0
  for _ in [0:n] do
    if x ≤ t then c := c + 1
    x := x + dx
  return c

/-- Number of `x₀ + i * dx` with `x < t` or `x == t`, generic scalar. -/
def countLtBEq {R : Type} [ROps R] (n : Nat) (x0 dx t : R) : Nat := Id.run do
  let mut c := 0
  let mut x := x0
  for _ in [0:n] do
    if x < t || x == t then c := c + 1
    x := x + dx
  return c

/-- `countLtBEq` on `Float`. -/
def countLtBEqFloat (n : Nat) (x0 dx t : Float) : Nat := Id.run do
  let mut c := 0
  let mut x := x0
  for _ in [0:n] do
    if x < t || x == t then c := c + 1
    x := x + dx
  return c

/-- Arithmetic and elementary functions through the generic projections. -/
def arith {R : Type} [ROps R] (n : Nat) (x0 dx : R) : R := Id.run do
  let mut acc := x0 - x0
  let mut x := x0
  for _ in [0:n] do
    acc := acc + ROps.sqrt (x * x) / (ROps.exp (-x) + x) - RNorm.rnorm x
    x := x + dx
  return acc

/-- `arith` on `Float`. -/
def arithFloat (n : Nat) (x0 dx : Float) : Float := Id.run do
  let mut acc := x0 - x0
  let mut x := x0
  for _ in [0:n] do
    acc := acc + Float.sqrt (x * x) / (Float.exp (-x) + x) - Float.abs x
    x := x + dx
  return acc

/-- Running maximum through a comparison, as in pivot search: generic over `Tensor R (Fin n)`. -/
def argMax {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x : R^[Fin n]) (h : 0 < n) : Nat := Id.run do
  let mut best := x[(⟨0, h⟩ : Fin n)]
  let mut k := 0
  for hi : i in [0:n] do
    let xi := x[(⟨i, hi.2.1⟩ : Fin n)]
    if best < xi then
      best := xi
      k := i
  return k

/-- `argMax` on a raw `FloatArray`. -/
def argMaxFloat (x : FloatArray) : Nat := Id.run do
  let mut best := x[0]!
  let mut k := 0
  for i in [0:x.size] do
    let xi := x[i]!
    if best < xi then
      best := xi
      k := i
  return k

def timeIt (name : String) (reps ops : Nat) (body : Nat → Nat) : IO Unit := do
  let mut guard := body 0
  let start ← IO.monoNanosNow
  for r in [0:reps] do
    guard := guard + body (r + 1)
  let stop ← IO.monoNanosNow
  let ns := Float.ofNat (stop - start)
  let perOp := ns / Float.ofNat (reps * ops)
  IO.println s!"{name}: {ns / 1.0e6} ms total, {perOp} ns/op (checksum {guard})"

def run (n reps : Nat) : IO Unit := do
  let dx := 1.0 / Float.ofNat n
  let half := 0.5
  let x : Tensor Float (Fin (n + 1)) :=
    Tensor.ofFn fun i => Float.ofNat ((i.1 * 7919) % 1031) / 1031.0
  let flat : FloatArray := FloatArray.mk <| Array.ofFn fun i : Fin (n + 1) =>
    Float.ofNat ((i.1 * 7919) % 1031) / 1031.0
  IO.println s!"n = {n}, reps = {reps}"
  timeIt "x ≤ t     Float        " reps n fun r => countLeFloat n (Float.ofNat r * dx) dx half
  timeIt "x ≤ t     generic R    " reps n fun r => countLe n (Float.ofNat r * dx) dx half
  timeIt "x < t ∨ ==  Float      " reps n fun r => countLtBEqFloat n (Float.ofNat r * dx) dx half
  timeIt "x < t ∨ ==  generic R  " reps n fun r => countLtBEq n (Float.ofNat r * dx) dx half
  timeIt "arith     Float        " reps n fun r =>
    (arithFloat n (Float.ofNat r * dx) dx).toUInt64.toNat
  timeIt "arith     generic R    " reps n fun r =>
    (arith n (Float.ofNat r * dx) dx).toUInt64.toNat
  timeIt "argMax    FloatArray   " reps (n + 1) fun r => argMaxFloat flat + r
  timeIt "argMax    Tensor R     " reps (n + 1) fun r => argMax x (Nat.succ_pos n) + r

end Benchmarks.ScalarCompareBenchmark

def main (args : List String) : IO Unit := do
  let nums := args.filterMap String.toNat?
  let n := nums.getD 0 1000000
  let reps := nums.getD 1 20
  Benchmarks.ScalarCompareBenchmark.run n reps
