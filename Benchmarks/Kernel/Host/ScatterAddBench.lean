/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.ScatterAdd
public import Benchmarks.Kernel.Host.Common

/-!
# Timings of the ordered scatter-add on the host

Not a test: `lake exe hostScatterAddBench [REPS]` builds and runs it. One thread.
For `Float32` and `Float64`, the compiled launch (`Host.scatterAddAuto` with the threshold `0`: the compiled
launch whenever its plan applies) against NumLean's generic loop (`ArrayType.tensorScatterAdd`), on the shapes
`a x b` of `a * b = 10^2, …, 10^7` indices:

* `rowSums`: `dst[i] += src[i, j]` (`src` row-major; the loop of a work item reads consecutive memory);
* `colSums`: `dst[j] += src[i, j]` (`src` row-major; a work item reads a column, with the stride `b`);
* `colSumsT`: `dst[j] += src[i, j]` with `src` column-major (consecutive memory again);
* `total`: `dst[0] += src[i, j]` (one work item);
* `inject`: `dst[i, j] += src[i, j]`, both row-major (one work item per index, a loop of one);

a first line with the cost of a call of 100 indices through the instance, through `TensorScatterAddOps.tensorScatterAdd` (not
specialised: about 0.5 us whichever instance, the generic one included) and through the structures directly; and
for `Complex64` the dispatch of the host (the real dispatch on the real, then the imaginary parts) against
NumLean's loop on `rowSums` and `colSums`.

Every number is the best of `REPS` measurements (default 5). The results are compared (they are equal by
`Host.Lemmas.scatterAddAuto_eq`; a difference would be a fault of the trusted base).
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.ScatterAddBench

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Benchmarks.Host

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- One row: the compiled launch against the generic loop, from `dst`, with the source `src`. -/
@[specialize] def row {m n : Nat} {q : Rank} {shape : Shape q} (op name : String) (reps : Nat)
    (F : Host.Family (fun p => (scatterRedN p).toKernel) R) (toFloat : R → Float)
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) : IO Unit := do
  let it := itersFor (2 * shape.numel)
  let sink (y : R^[m]) : Float := if h : 0 < m then toFloat y[(⟨m - 1, by omega⟩ : Fin m)] else 0
  let (tk, s1) ← timeLoop reps it dst (fun d => Host.scatterAddAuto F 0 src srcMap d dstMap) sink
  let (tg, s2) ← timeLoop reps it dst (fun d => ArrayType.tensorScatterAdd src srcMap d dstMap) sink
  let same := (Host.scatterAddAuto F 0 src srcMap dst dstMap).toVector.toArray ==
    (ArrayType.tensorScatterAdd src srcMap dst dstMap).toVector.toArray
  IO.println s!"{op} {name} {shape.numel}: compiled {showNs tk}, NumLean {showNs tg}, NumLean/compiled {fmt2 (tg / tk)}, equal {same}   ({s1} {s2})"

/-- The five patterns on the shape `a x b`. -/
@[specialize] def shapes (name : String) (ofFloat : Float → R) (toFloat : R → Float)
    (F : Host.Family (fun p => (scatterRedN p).toKernel) R) (reps a b : Nat) : IO Unit := do
  let a := a + (← IO.rand 0 0)
  let src : R^[(h(a, b)).numel] := mk ofFloat _ 3
  let rm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.rowMajorMap h(a, b)
  let cm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.colMajorMap h(a, b)
  row "rowSums" name reps F toFloat src rm (mk ofFloat a 5) (FinHTupleMap.fstMap h(a) h(b))
  row "colSums" name reps F toFloat src rm (mk ofFloat b 5) (FinHTupleMap.sndMap h(a) h(b))
  row "colSumsT" name reps F toFloat src cm (mk ofFloat b 5) (FinHTupleMap.sndMap h(a) h(b))
  row "total" name reps F toFloat src rm (mk ofFloat 1 5) (FinHTupleMap.const h(a, b) h(1) h(0) (by simp))
  row "inject" name reps F toFloat src rm (mk ofFloat _ 5) rm

/-- The complex dispatch (`Host.Cx.tensorScatterAddOpsAuto64`: the real dispatch on the parts) against NumLean's
loop, on the sums of the rows and of the columns of a row-major matrix of `Complex64`. -/
def complexShapes (reps a b : Nat) : IO Unit := do
  let a := a + (← IO.rand 0 0)
  let re0 : Float^[(h(a, b)).numel] := mk id _ 3
  let im0 : Float^[(h(a, b)).numel] := mk id _ 4
  let src : Tensor Complex64 (Fin (h(a, b)).numel) := Tensor.ofFn fun i => ⟨re0[i], im0[i]⟩
  let ra : Float^[a] := mk id a 5
  let rb : Float^[b] := mk id b 5
  let rm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.rowMajorMap h(a, b)
  let it := itersFor (4 * a * b)
  let sink {m : Nat} (y : Tensor Complex64 (Fin m)) : Float := if h : 0 < m then y[(⟨m - 1, by omega⟩ : Fin m)].re else 0
  let one {m : Nat} (op : String) (dst : Tensor Complex64 (Fin m)) (dstMap : Layout h(a, b) h(m)) : IO Unit := do
    let (tk, s1) ← timeLoop reps it dst (fun d => Host.Cx.tensorScatterAddOpsAuto64.tensorScatterAdd src rm d dstMap) sink
    let (tg, s2) ← timeLoop reps it dst (fun d => ArrayType.tensorScatterAdd src rm d dstMap) sink
    IO.println s!"{op} c64 {a * b}: dispatch {showNs tk}, NumLean {showNs tg}, NumLean/dispatch {fmt2 (tg / tk)}   ({s1} {s2})"
  one "rowSums" (Tensor.ofFn fun i => ⟨ra[i], 0⟩) (FinHTupleMap.fstMap h(a) h(b))
  one "colSums" (Tensor.ofFn fun i => ⟨rb[i], 0⟩) (FinHTupleMap.sndMap h(a) h(b))

/-- The overhead of the dispatch below its threshold, through the instances. -/
def small (reps : Nat) : IO Unit := do
  let a := 10 + (← IO.rand 0 0)
  let b := 10
  let rm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.rowMajorMap h(a, b)
  let s64 : Float^[(h(a, b)).numel] := mk id _ 3
  let it := 100000
  let sinkR {m : Nat} (y : Float^[m]) : Float := if h : 0 < m then y[(⟨m - 1, by omega⟩ : Fin m)] else 0
  let (t1, _) ← timeLoop reps it (mk id a 5) (fun d => TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Float64) s64 rm d
    (FinHTupleMap.fstMap h(a) h(b))) sinkR
  let (t2, _) ← timeLoop reps it (mk id a 5) (fun d => ArrayType.tensorScatterAdd s64 rm d
    (FinHTupleMap.fstMap h(a) h(b))) sinkR
  let (t5, _) ← timeLoop reps it (mk id a 5) (fun d => (NumLean.Internal.instTensorScatterAddOpsOfArrayType
    (Ks := Buffer Float64)).tensorScatterAdd s64 rm d (FinHTupleMap.fstMap h(a) h(b))) sinkR
  let (t6, _) ← timeLoop reps it (mk id a 5) (fun d => Host.scatterAddAuto scatterRedN.host64 256 s64 rm d
    (FinHTupleMap.fstMap h(a) h(b))) sinkR
  let (t7, _) ← timeLoop reps it (mk id a 5) (fun d => (Host.tensorScatterAddOpsAuto64).tensorScatterAdd s64 rm d
    (FinHTupleMap.fstMap h(a) h(b))) sinkR
  let (t8, _) ← timeLoop reps it (mk id a 5) (fun d => letI : TensorScatterAddOps (Buffer Float64) Float64 := instTensorScatterAddOpsOfArrayType
    TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Float64) s64 rm d (FinHTupleMap.fstMap h(a) h(b))) sinkR
  let (t9, _) ← timeLoop reps it (mk id a 5) (fun d => letI : TensorScatterAddOps (Buffer Float64) Float64 := Host.tensorScatterAddOpsAuto64
    TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Float64) s64 rm d (FinHTupleMap.fstMap h(a) h(b))) sinkR
  IO.println s!"small (100 indices): the generic instance as a structure, f64 {showNs t5}; scatterAddAuto {showNs t6}; the structure {showNs t7}; tensorScatterAdd with the generic instance {showNs t8}, with the dispatch {showNs t9}"
  let re0 : Float^[(h(a, b)).numel] := mk id _ 3
  let src : Tensor Complex64 (Fin (h(a, b)).numel) := Tensor.ofFn fun i => ⟨re0[i], re0[i]⟩
  let ra : Float^[a] := mk id a 5
  let d0 : Tensor Complex64 (Fin a) := Tensor.ofFn fun i => ⟨ra[i], 0⟩
  let sinkC {m : Nat} (y : Tensor Complex64 (Fin m)) : Float := if h : 0 < m then y[(⟨m - 1, by omega⟩ : Fin m)].re else 0
  let (t3, _) ← timeLoop reps it d0 (fun d => TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Complex64) src rm d
    (FinHTupleMap.fstMap h(a) h(b))) sinkC
  let (t4, _) ← timeLoop reps it d0 (fun d => ArrayType.tensorScatterAdd src rm d (FinHTupleMap.fstMap h(a) h(b))) sinkC
  IO.println s!"small (100 indices): instance f64 {showNs t1}, NumLean {showNs t2}; instance c64 {showNs t3}, NumLean {showNs t4}"

def main (args : List String) : IO Unit := do
  let reps := (args.head? >>= String.toNat?).getD 5
  small reps
  if args.length > 1 then return
  for (a, b) in [(10, 10), (100, 100), (1000, 100), (100, 1000), (1000, 1000)] do
    complexShapes reps a b
  for (a, b) in [(10, 10), (100, 10), (10, 100), (100, 100), (1000, 100), (100, 1000), (1000, 1000), (3000, 3000)] do
    shapes "f32" Float.toFloat32 Float32.toFloat scatterRedN.host32 reps a b
    shapes "f64" id id scatterRedN.host64 reps a b

end NumLean.Benchmarks.Host.ScatterAddBench

def main (args : List String) : IO Unit := NumLean.Benchmarks.Host.ScatterAddBench.main args
