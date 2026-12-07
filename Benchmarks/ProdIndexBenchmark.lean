/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# Product-index access benchmark

Times element reads `x[(i, j)]` on a `Float` matrix indexed by `Fin m × Fin n` (and the nested
`Fin a × (Fin b × Fin c)`) against a hand-written flat `i * n + j` loop on the underlying
`FloatArray`, and against the old `finProdFinEquiv`-based offset (`sumOldEquiv`) for reference.
Sizes come from the command line so nothing is constant-folded.

Run with `lake exe prodIndexBenchmark [m] [n] [reps]`.
-/

open NumLean

namespace Benchmarks.ProdIndexBenchmark

/-- Sum of all entries, reading through `Tensor` product indexing. -/
def sumTensor (m n : Nat) (x : Tensor Float (Fin m × Fin n)) (bias : Float) : Float := Id.run do
  let mut acc := bias
  for hi : i in [0:m] do
    for hj : j in [0:n] do
      acc := acc + x[((⟨i, hi.2.1⟩ : Fin m), (⟨j, hj.2.1⟩ : Fin n))]
  return acc

/-- Same sum with untyped `Nat × Nat` indices (`UntypedIndex` path). -/
def sumTensorNat (m n : Nat) (x : Tensor Float (Fin m × Fin n)) (bias : Float) : Float := Id.run do
  let mut acc := bias
  for hi : i in [0:m] do
    for hj : j in [0:n] do
      acc := acc + x[(i, j)]'⟨hi.2.1, hj.2.1⟩
  return acc

/-- Same sum through the nested product `Fin a × (Fin b × Fin c)`. -/
def sumTensor3 (a b c : Nat) (x : Tensor Float (Fin a × (Fin b × Fin c))) (bias : Float) :
    Float := Id.run do
  let mut acc := bias
  for hi : i in [0:a] do
    for hj : j in [0:b] do
      for hk : k in [0:c] do
        acc := acc + x[((⟨i, hi.2.1⟩ : Fin a), (⟨j, hj.2.1⟩ : Fin b), (⟨k, hk.2.1⟩ : Fin c))]
  return acc

/-- Hand-written flat loop `i * n + j` on the raw `FloatArray`. -/
def sumFlat (m n : Nat) (x : FloatArray) (bias : Float) : Float := Id.run do
  let mut acc := bias
  for i in [0:m] do
    for j in [0:n] do
      acc := acc + x[i * n + j]!
  return acc

/-- Hand-written flat triple loop `(i * b + j) * c + k`, the reference for `sumTensor3`. -/
def sumFlat3 (a b c : Nat) (x : FloatArray) (bias : Float) : Float := Id.run do
  let mut acc := bias
  for i in [0:a] do
    for j in [0:b] do
      for k in [0:c] do
        acc := acc + x[(i * b + j) * c + k]!
  return acc

/-- Flat loop that computes the offset through `finProdFinEquiv`, as the old instance did. -/
def sumOldEquiv (m n : Nat) (x : FloatArray) (bias : Float) : Float := Id.run do
  let mut acc := bias
  for hi : i in [0:m] do
    for hj : j in [0:n] do
      acc := acc + x[(finProdFinEquiv ((⟨i, hi.2.1⟩ : Fin m), (⟨j, hj.2.1⟩ : Fin n))).1]!
  return acc

def timeIt (name : String) (reps accesses : Nat) (body : Nat → Float) : IO Unit := do
  let mut guard := body 0
  let start ← IO.monoNanosNow
  for r in [0:reps] do
    guard := guard + body (r + 1)
  let stop ← IO.monoNanosNow
  let ns := Float.ofNat (stop - start)
  let perAccess := ns / Float.ofNat (reps * accesses)
  IO.println s!"{name}: {ns / 1.0e6} ms total, {perAccess} ns/access (checksum {guard})"

def run (m n reps : Nat) : IO Unit := do
  let x : Tensor Float (Fin m × Fin n) :=
    Tensor.ofFn fun ij => Float.ofNat ((ij.1.1 * 17 + ij.2.1 * 3) % 1024) / 1024.0
  let flat : FloatArray := FloatArray.mk <| Array.ofFn fun k : Fin (m * n) =>
    Float.ofNat (((k.1 / n) * 17 + (k.1 % n) * 3) % 1024) / 1024.0
  let b := n / 4 + 1
  let c := n / b
  let y : Tensor Float (Fin m × (Fin b × Fin c)) :=
    Tensor.ofFn fun ijk =>
      Float.ofNat ((ijk.1.1 * 17 + (ijk.2.1.1 * c + ijk.2.2.1) * 3) % 1024) / 1024.0
  IO.println s!"m = {m}, n = {n}, reps = {reps}"
  timeIt "flat FloatArray i*n+j      " reps (m * n) fun r => sumFlat m n flat (Float.ofNat r)
  timeIt "Tensor x[(i, j)]           " reps (m * n) fun r => sumTensor m n x (Float.ofNat r)
  timeIt "Tensor x[(i, j)] Nat idx   " reps (m * n) fun r => sumTensorNat m n x (Float.ofNat r)
  timeIt "flat (i*b+j)*c+k           " reps (m * b * c) fun r =>
    sumFlat3 m b c flat (Float.ofNat r)
  timeIt "Tensor x[(i, j, k)] nested " reps (m * b * c) fun r =>
    sumTensor3 m b c y (Float.ofNat r)
  timeIt "flat via finProdFinEquiv   " reps (m * n) fun r => sumOldEquiv m n flat (Float.ofNat r)

end Benchmarks.ProdIndexBenchmark

def main (args : List String) : IO Unit := do
  let nums := args.filterMap String.toNat?
  let m := nums.getD 0 512
  let n := nums.getD 1 512
  let reps := nums.getD 2 20
  Benchmarks.ProdIndexBenchmark.run m n reps
