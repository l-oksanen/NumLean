/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-! `Complex64` GEMV/GEMM on `Tensor Complex64 (Fin _)` (storage `Buffer Complex64`): the generic
`USize`-stride Lean loops (`ArrayType.tensorGemv`/`tensorGemm`, the methods of
`instTensorRingOpsOfArrayType`) vs the instance (`instTensorRingOpsBufferComplex64`, whose code in a compiled
program is the dispatch `KernelLang.Host.Cx.tensorRingOpsAuto64`: the same loops below the cutoffs, the compiled
kernels from them on).
Square row-major `n × n` operands, `y := alpha * A x` with the output threaded through the loop so
it is updated in place.

It also compares the real action on `Complex64^[n]` (the instances `SMul Float`, `Axpy Float`, `Inner Float`
that instance search finds) with the route through the complex scalar (`algebraMap r : Complex64`, i.e. the
complex `tensorScal`/`tensorAxpy`/`tensorDot`) and with the generic Lean loops
`Tensor.Internal.realScal`/`realAxpy`/`realInner` named explicitly: `r • x`, `Axpy.axpy r x y` and
`inner Float x y` against `RCOps.re (inner Complex64 x y)`.  Scal and axpy thread their output through the loop
so the update is in place; the dot threads an accumulator.

Run compiled: `lake exe complex64GemvBenchmark`. -/

open NumLean Tensor

namespace Benchmarks.Complex64GemvBenchmark

def rand (seed i : Nat) : Float :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

def mkVec (n seed : Nat) : Tensor Complex64 (Fin n) :=
  Tensor.ofFn fun i => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩

def checksum {n : Nat} (xs : Tensor Complex64 (Fin n)) : Float := Id.run do
  let mut acc := 0.0
  for h : i in [0:n] do
    let z := xs[(⟨i, h.2.1⟩ : Fin n)]
    acc := acc + z.re + z.im
  return acc

def alpha : Complex64 := ⟨0.5, -0.25⟩
def beta : Complex64 := ⟨0, 0⟩

/-- Nanoseconds per call of `f`, iterated `reps` times on its own output; best of 5 trials. -/
def timeLoop {α} (reps : Nat) (init : α) (f : α → α) : IO (Float × α) := do
  let mut best := 0.0
  let mut x := init
  for trial in [0:5] do
    let t0 ← IO.monoNanosNow
    for _ in [0:reps] do
      x := f x
    let t1 ← IO.monoNanosNow
    let t := (t1 - t0).toFloat / reps.toFloat
    if trial == 0 || t < best then best := t
  return (best, x)

/-- `x ≥ 0` rounded to `d` decimals and printed with exactly `d` decimals. -/
def fixedDecimals (x : Float) (d : Nat) : String :=
  let p := 10 ^ d
  let k := (x * p.toFloat).round.toUInt64.toNat
  let frac := toString (k % p)
  s!"{k / p}.{"".pushn '0' (d - frac.length)}{frac}"

/-- A time in nanoseconds with at least 4 significant digits from `100 ns` on: ns with one decimal
below `1e3 ns`, µs with three decimals below `1e6 ns`, ms with three decimals above. -/
def fmt (ns : Float) : String :=
  if ns < 1e3 then s!"{fixedDecimals ns 1} ns"
  else if ns < 1e6 then s!"{fixedDecimals (ns / 1e3) 3} µs"
  else s!"{fixedDecimals (ns / 1e6) 3} ms"

def benchGemv (n reps : Nat) : IO Unit := do
  let A : Tensor Complex64 (Fin (h(n, n).numel)) := mkVec _ 1
  let x := mkVec n 2
  let y := mkVec n 3
  let amap := FinHTupleMap.rowMajorMap h(n, n)
  let vmap := FinHTupleMap.rowMajorMap h(n)
  let hy := FinHTupleMap.Lemmas.injective_rowMajorMap h(n)
  let (tImpl, yImpl) ← timeLoop reps y fun y =>
    ArrayType.tensorGemv false alpha (some beta) A amap x vmap y vmap hy
  let (tNative, yNative) ← timeLoop reps y fun y =>
    TensorRingOps.tensorGemv false alpha (some beta) A amap x vmap y vmap hy
  IO.println s!"GEMV {n}x{n}: Lean loops {fmt tImpl}, instance {fmt tNative}, \
    speedup {(tImpl / tNative * 10).round / 10}x (checksums {checksum yImpl} / {checksum yNative})"

def benchGemm (n reps : Nat) : IO Unit := do
  let A : Tensor Complex64 (Fin (h(n, n).numel)) := mkVec _ 1
  let B : Tensor Complex64 (Fin (h(n, n).numel)) := mkVec _ 2
  let C : Tensor Complex64 (Fin (h(n, n).numel)) := mkVec _ 3
  let map := FinHTupleMap.rowMajorMap h(n, n)
  let hc := FinHTupleMap.Lemmas.injective_rowMajorMap h(n, n)
  let (tImpl, cImpl) ← timeLoop reps C fun C =>
    ArrayType.tensorGemm false false alpha (some beta) A map.unitBatch B map.unitBatch C map.unitBatch
      (FinHTupleMap.Lemmas.injective_unitBatch hc)
  let (tNative, cNative) ← timeLoop reps C fun C =>
    TensorRingOps.tensorGemm false false alpha (some beta) A map.unitBatch B map.unitBatch C map.unitBatch
      (FinHTupleMap.Lemmas.injective_unitBatch hc)
  IO.println s!"GEMM {n}x{n}: Lean loops {fmt tImpl}, instance {fmt tNative}, \
    speedup {(tImpl / tNative * 10).round / 10}x (checksums {checksum cImpl} / {checksum cNative})"

/-! ### Real action on `Complex64^[n]` against the complex-scalar route -/

def mkTensor (n seed : Nat) : Complex64^[n] :=
  Tensor.ofFn fun i : Fin n => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩

def tensorChecksum {n : Nat} (x : Complex64^[n]) : Float := checksum x

def report (op : String) (n : Nat) (tComplex tInst tLoop : Float) (cComplex cInst cLoop : Float) :
    IO Unit :=
  IO.println s!"{op} n = {n}: complex route {fmt tComplex}, instance {fmt tInst}, Lean loop {fmt tLoop}, \
    instance/loop {(tInst / tLoop * 100).round / 100} (checksums {cComplex} / {cInst} / {cLoop})"

/-- The real factor is close to `1` so that the threaded output stays finite and normal. -/
def realFactor : Float := 0.9999999

def benchRealScal (n reps : Nat) : IO Unit := do
  let r := realFactor
  let c : Complex64 := AlgebraOps.algebraMap r
  let x := mkTensor n 1
  let (tComplex, xComplex) ← timeLoop reps x fun x => c • x
  let (tInst, xInst) ← timeLoop reps x fun x => r • x
  let (tLoop, xLoop) ← timeLoop reps x fun x => Tensor.Internal.realScal r x
  report "scal" n tComplex tInst tLoop (tensorChecksum xComplex) (tensorChecksum xInst) (tensorChecksum xLoop)

def benchRealAxpy (n reps : Nat) : IO Unit := do
  let r := 1e-9
  let c : Complex64 := AlgebraOps.algebraMap r
  let x := mkTensor n 1
  let y := mkTensor n 2
  let (tComplex, yComplex) ← timeLoop reps y fun y => Axpy.axpy c x y
  let (tInst, yInst) ← timeLoop reps y fun y => Axpy.axpy r x y
  let (tLoop, yLoop) ← timeLoop reps y fun y => Tensor.Internal.realAxpy r x y
  report "axpy" n tComplex tInst tLoop (tensorChecksum yComplex) (tensorChecksum yInst) (tensorChecksum yLoop)

def benchRealInner (n reps : Nat) : IO Unit := do
  let x := mkTensor n 1
  let y := mkTensor n 2
  let (tComplex, sComplex) ← timeLoop reps 0.0 fun s =>
    s + RCOps.re (R := Float) (inner Complex64 x y)
  let (tInst, sInst) ← timeLoop reps 0.0 fun s => s + inner Float x y
  let (tLoop, sLoop) ← timeLoop reps 0.0 fun s => s + Tensor.Internal.realInner (R := Float) x y
  report "inner" n tComplex tInst tLoop sComplex sInst sLoop

def benchRealAction (n reps : Nat) : IO Unit := do
  benchRealScal n reps
  benchRealAxpy n reps
  benchRealInner n reps

def run : IO Unit := do
  benchGemv 1 200000
  benchGemv 10 100000
  benchGemv 32 20000
  benchGemv 256 400
  benchGemm 10 20000
  benchGemm 32 1000
  benchGemm 256 2
  benchRealAction 16 200000
  benchRealAction 1024 20000
  benchRealAction 65536 400

end Benchmarks.Complex64GemvBenchmark

def main : IO Unit :=
  Benchmarks.Complex64GemvBenchmark.run
