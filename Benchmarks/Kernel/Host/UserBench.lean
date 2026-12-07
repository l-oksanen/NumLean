/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Benchmarks.Kernel.Host.Common

/-!
# What user code gets: the tensor operations of `Float64` and `Complex64` through the ordinary API

Not a test: `lake exe hostUserBench [REPS]` builds and runs it. One thread.

A program that knows nothing of the kernel language: `x.dot y`, `Axpy.axpy a x y`, `A *ᵥ x` and `A *ᵥ B`
(`NumLean/Tensor/LinAlg.lean`, `NumLean/Tensor/Algebra/Ops.lean`) on `Float64^[n]`, `Float64^[n, n]` and
`Complex64^[n, n]`, at a small and at a large size, each written twice:

* `instance`: as a user writes it. The instance of `Float64` is the dispatch `KernelLang.Host.tensorRingOpsAuto64`
  (the generic loops below the thresholds, the compiled kernels from them on); the code of the instance of
  `Complex64` is `KernelLang.Host.Cx.tensorRingOpsAuto64`;
* `loops`: the same expression with NumLean's generic loops as a local instance (`instTensorRingOpsOfArrayType`,
  named): what the same user code ran before the dispatch was the instance.

One line per measurement: `operation n instance loops ratio` (nanoseconds per call, the best of `REPS`
measurements, default 5). The numbers are in `docs/performance/host.md`.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.UserBench

open NumLean NumLean.Tensor NumLean.Benchmarks.Host

/-- The number of calls of a measurement for a problem of `work` scalar operations. -/
def itersForU (work : Nat) : Nat := itersFor work (cap := 2000000) (budget := 40000000)

/-- One line of the table. -/
def line (op : String) (n : Nat) (ti tl si sl : Float) : IO Unit :=
  IO.println s!"{op} {n}: instance {showNs ti}, loops {showNs tl}, loops/instance {(tl / ti * 100).round / 100} (checksums {si} / {sl})"

def vecF (n seed : Nat) : Float64^[n] := Tensor.ofFn fun i => Float.ofNat ((i.val * 7 + seed) % 13) * 0.01 + 0.001

def matF (n seed : Nat) : Float64^[n, n] :=
  Tensor.ofFn fun ij => Float.ofNat ((ij.1.val * 31 + ij.2.val * 7 + seed) % 17) * 0.01 + 0.001

def matC (n seed : Nat) : Complex64^[n, n] :=
  Tensor.ofFn fun ij => ⟨Float.ofNat ((ij.1.val * 31 + ij.2.val * 7 + seed) % 17) * 0.01 + 0.001,
    Float.ofNat ((ij.1.val * 5 + ij.2.val * 11 + seed) % 19) * 0.01 - 0.05⟩

/-! ### As a user writes it -/

@[noinline] def dotInst (n : Nat) (x y : @& Float64^[n]) : Float64 := x.dot y
@[noinline] def axpyInst (n : Nat) (a : Float64) (x : @& Float64^[n]) (y : Float64^[n]) : Float64^[n] := Axpy.axpy a x y
@[noinline] def matVecInst (n : Nat) (A : @& Float64^[n, n]) (x : @& Float64^[n]) : Float64^[n] := A *ᵥ x
@[noinline] def matMulInst (n : Nat) (A B : @& Float64^[n, n]) : Float64^[n, n] := A *ᵥ B
@[noinline] def cmatMulInst (n : Nat) (A B : @& Complex64^[n, n]) : Complex64^[n, n] := A *ᵥ B

/-! ### The same expressions with the generic loops as the instance -/

section Loops

local instance (priority := high) loopsF : TensorRingOps (Buffer Float64) Float64 := instTensorRingOpsOfArrayType
local instance (priority := high) loopsC : TensorRingOps (Buffer Complex64) Complex64 := instTensorRingOpsOfArrayType

@[noinline] def dotLoops (n : Nat) (x y : @& Float64^[n]) : Float64 := x.dot y
@[noinline] def axpyLoops (n : Nat) (a : Float64) (x : @& Float64^[n]) (y : Float64^[n]) : Float64^[n] := Axpy.axpy a x y
@[noinline] def matVecLoops (n : Nat) (A : @& Float64^[n, n]) (x : @& Float64^[n]) : Float64^[n] := A *ᵥ x
@[noinline] def matMulLoops (n : Nat) (A B : @& Float64^[n, n]) : Float64^[n, n] := A *ᵥ B
@[noinline] def cmatMulLoops (n : Nat) (A B : @& Complex64^[n, n]) : Complex64^[n, n] := A *ᵥ B

end Loops

def firstV {n : Nat} (y : Float64^[n]) : Float := if h : 0 < n then y[(⟨0, h⟩ : Fin n)] else 0

def firstM {n : Nat} (y : Float64^[n, n]) : Float := if h : 0 < n then y[(⟨0, h⟩ : Fin n), (⟨0, h⟩ : Fin n)] else 0

def firstC {n : Nat} (y : Complex64^[n, n]) : Float :=
  if h : 0 < n then (y[(⟨0, h⟩ : Fin n), (⟨0, h⟩ : Fin n)]).re else 0

def vectors (reps n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  let x := vecF n 1
  let y := vecF n 2
  let it := itersForU n
  let (ti, si) ← timeLoop reps it (0 : Float) (fun acc => acc * 0.5 + dotInst n x y) id
  let (tl, sl) ← timeLoop reps it (0 : Float) (fun acc => acc * 0.5 + dotLoops n x y) id
  line "dot" n0 ti tl si sl
  let (ti, si) ← timeLoop reps it (vecF n 3) (fun y => axpyInst n 0.001 x y) firstV
  let (tl, sl) ← timeLoop reps it (vecF n 3) (fun y => axpyLoops n 0.001 x y) firstV
  line "axpy" n0 ti tl si sl

def matrices (reps n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  let A := matF n 1
  let B := matF n 2
  let x := vecF n 4
  let (ti, si) ← timeLoop reps (itersForU (n * n)) (0 : Float) (fun acc => acc * 0.5 + firstV (matVecInst n A x)) id
  let (tl, sl) ← timeLoop reps (itersForU (n * n)) (0 : Float) (fun acc => acc * 0.5 + firstV (matVecLoops n A x)) id
  line "matVecMul" n0 ti tl si sl
  let (ti, si) ← timeLoop reps (itersForU (n * n * n)) (0 : Float) (fun acc => acc * 0.5 + firstM (matMulInst n A B)) id
  let (tl, sl) ← timeLoop reps (itersForU (n * n * n)) (0 : Float) (fun acc => acc * 0.5 + firstM (matMulLoops n A B)) id
  line "matMul" n0 ti tl si sl
  let C := matC n 1
  let D := matC n 2
  let (ti, si) ← timeLoop reps (itersForU (4 * n * n * n)) (0 : Float) (fun acc => acc * 0.5 + firstC (cmatMulInst n C D)) id
  let (tl, sl) ← timeLoop reps (itersForU (4 * n * n * n)) (0 : Float) (fun acc => acc * 0.5 + firstC (cmatMulLoops n C D)) id
  line "matMul(Complex64)" n0 ti tl si sl

end NumLean.Benchmarks.Host.UserBench

open NumLean.Benchmarks.Host NumLean.Benchmarks.Host.UserBench in
/-- The timing program. -/
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 5
  for n in [4, 64, 1000, 100000] do
    vectors reps n
  for n in [4, 16, 64, 288] do
    matrices reps n
