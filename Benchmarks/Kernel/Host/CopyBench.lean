/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.CsimpSwaps
public import Benchmarks.Kernel.Host.Common
public import Tests.Kernel.Host.AxpySelfGerUtil

/-!
# Timings of `copySlice` on the host: the compiled launch against NumLean's loop

Not a test: `lake exe hostCopyBench [REPS]` builds and runs it. One thread. For
`Float32` and `Float64`, `Host.Ops.copySlice` (one launch in place of `updN .set`) against NumLean's loop
(`ArrayType.copySlice`: a strided walk, or one `memcpy` for two contiguous layouts), on `a x b` matrices:

* `transpose`: a column-major source into a row-major destination;
* `strided`: every second entry of a vector into a contiguous one (`a * b` entries);
* `block`: an `a x b` block of a row-major `(a + 3) x (2 b)` matrix into a contiguous one;
* `contig`: two row-major layouts (NumLean's loop is one `memcpy`; the dispatch keeps it).

The results are compared (they are equal: `Host.Lemmas.copySliceAuto_eq`).
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.CopyBench

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Benchmarks.Host
open NumLean.Tests.KernelLang.Host.SelfGer (block)

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- One row. -/
@[specialize] def row {n m : Nat} {q : Rank} {shape : Shape q} (op name : String) (reps : Nat) (bits : R → UInt64)
    (toFloat : R → Float) (F : Host.Family (fun r => (updN .set r).toKernel) R) (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) : IO Unit := do
  let it := itersFor shape.numel
  let sink (y : R^[m]) : Float := if h : 0 < m then toFloat y[(⟨m - 1, by omega⟩ : Fin m)] else 0
  let (tk, s1) ← timeLoop reps it dst (fun d => Host.Ops.copySlice F src srcMap d dstMap hdst) sink
  let (tg, s2) ← timeLoop reps it dst (fun d => ArrayType.copySlice src srcMap d dstMap hdst) sink
  let same := (Host.Ops.copySlice F src srcMap dst dstMap hdst).toVector.toList.map bits ==
    (ArrayType.copySlice src srcMap dst dstMap hdst).toVector.toList.map bits
  IO.println s!"{op} {name} {shape.numel}: compiled {showNs tk}, NumLean {showNs tg}, NumLean/compiled {fmt2 (tg / tk)}, equal {same}   ({s1} {s2})"

/-- The patterns on the shape `a x b`. -/
@[specialize] def shapes (name : String) (ofFloat : Float → R) (bits : R → UInt64) (toFloat : R → Float)
    (F : Host.Family (fun r => (updN .set r).toKernel) R) (reps a b : Nat) : IO Unit := do
  let a := a + (← IO.rand 0 0)
  let src : R^[(h(a, b)).numel] := mk ofFloat _ 3
  let rm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.rowMajorMap h(a, b)
  let cm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.colMajorMap h(a, b)
  have hrm : rm.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  row "transpose" name reps bits toFloat F src cm (mk ofFloat _ 5) rm hrm
  row "contig" name reps bits toFloat F src rm (mk ofFloat _ 5) rm hrm
  let n := a * b
  let srcS : R^[2 * n + 1] := mk ofFloat _ 3
  let sS : Layout h(n) h(2 * n + 1) := FinHTupleMap.strided1D 0 2 (by omega)
  let dC : Layout h(n) h(n) := Layout.contiguous1D 0 (by omega)
  have hdC : dC.Injective := FinHTupleMap.Lemmas.injective_contiguous1D _ _
  row "strided" name reps bits toFloat F srcS sS (mk ofFloat n 5) dC hdC
  let srcB : R^[(h(a + 3, 2 * b)).numel] := mk ofFloat _ 3
  row "block" name reps bits toFloat F srcB (block (a + 3) (2 * b) a b 1 0 (by omega) (by omega)) (mk ofFloat _ 5) rm hrm

def main (args : List String) : IO Unit := do
  let reps := (args.head? >>= String.toNat?).getD 5
  for (a, b) in [(10, 10), (30, 30), (100, 100), (300, 300), (1000, 1000), (3000, 3000)] do
    shapes "f32" Float.toFloat32 (fun x => x.toBits.toUInt64) Float32.toFloat updN.set.host32 reps a b
    shapes "f64" id Float.toBits id updN.set.host64 reps a b

end NumLean.Benchmarks.Host.CopyBench

def main (args : List String) : IO Unit := NumLean.Benchmarks.Host.CopyBench.main args
