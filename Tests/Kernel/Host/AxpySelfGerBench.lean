module

public import NumLean
public import NumLean.Kernel.Host.AxpySelf
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.AxpySelf
public import Tests.Kernel.Host.AxpySelfGerUtil

/-!
# Timings of `axpySelfD` and `gerD` on the host

Not a test: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.AxpySelfGerBench [REPS [self | ger]]` builds and runs it.
One thread. For `Float32` and `Float64`:

* `axpySelf`: `Host.Ops.axpySelfD` (one launch in place of `axpySelfN`: the new compiled form) against
  `Host.Ops.axpySelfR` (a gather and a launch of `scatterOpK .axpy`: the old compiled form) and NumLean's
  `TensorRingOps.tensorAxpySelf` (the generic instance), for `n = 1000, …, 10^7` entries, through the two
  contiguous halves of a tensor and through the entries at even and at odd positions (stride 2).

Every number is the best of `REPS` measurements (default 5); a measurement of a small size is the time of a loop
of calls divided by their number. The updates run in place on a tensor that only the loop holds. The results of
the kernels differ in bits from NumLean's generic operations (the kernels fuse), so nothing is compared here: the
comparison with the interpreter is `Tests/Kernel/Host/AxpySelfGerRun.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.SelfGer

open NumLean.KernelLang NumLean NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [TensorRingOps Rs R]

/-- One row: the new compiled form `fnew`, the old compiled form `fold` and NumLean's generic instance `fgen`,
each from `init`. -/
@[specialize] def row3 {α : Type} (op name : String) (n reps iters : Nat) (init : Unit → α)
    (fnew fold fgen : α → α) (sink : α → Float) : IO Unit := do
  let (tn, s1) ← timeLoop reps iters (init ()) fnew sink
  let (tOld, s2) ← timeLoop reps iters (init ()) fold sink
  let (tg, s3) ← timeLoop reps iters (init ()) fgen sink
  IO.println s!"{op} {name} n = {n}: new compiled {showNs tn}, old compiled {showNs tOld}, NumLean {showNs tg}, new/NumLean {showG (tn / tg)}   (checksums {s1} {s2} {s3})"

/-- `axpySelf` at one size: `n` entries updated, through the two halves and through the even and odd entries. -/
@[specialize] def self (name : String) (ofFloat : Float → R) (toFloat : R → Float)
    (F : Host.Family (fun r => (axpySelfN r).toKernel) R) (L : Host.LibCodes R) (reps n : Nat) : IO Unit := do
  let n := n + (← IO.rand 0 0)
  let a : R := ofFloat 0.001
  let it := itersFor (4 * n)
  let sinkV {m : Nat} (y : R^[m]) : Float := if h : 0 < m then toFloat y[(⟨m - 1, by omega⟩ : Fin m)] else 0
  -- `data[n + i] := a * data[i] + data[n + i]`
  let src : Layout h(n) h(2 * n) := Layout.contiguous1D 0 (by omega)
  let dst : Layout h(n) h(2 * n) := Layout.contiguous1D n (by omega)
  have hdst : dst.Injective := FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)
  have hdis : Disjoint src.range dst.range := halves_disjoint n
  row3 "axpySelf contiguous" name n reps it (fun _ => mk ofFloat (2 * n) 5)
    (fun d => Host.Ops.axpySelfD F a d src dst hdst hdis) (fun d => Host.Ops.axpySelfR L a d src dst hdst)
    (fun d => TensorRingOps.tensorAxpySelf a d src dst hdst hdis) sinkV
  -- `data[2 i + 1] := a * data[2 i] + data[2 i + 1]`
  let srcS : Layout h(n) h(2 * n + 1) := FinHTupleMap.strided1D 0 2 (by omega)
  let dstS : Layout h(n) h(2 * n + 1) := FinHTupleMap.strided1D 1 2 (by omega)
  have hdstS : dstS.Injective := FinHTupleMap.Lemmas.injective_strided1D 1 2 (by omega)
  have hdisS : Disjoint srcS.range dstS.range := evenOdd_disjoint n
  row3 "axpySelf stride 2" name n reps it (fun _ => mk ofFloat (2 * n + 1) 5)
    (fun d => Host.Ops.axpySelfD F a d srcS dstS hdstS hdisS) (fun d => Host.Ops.axpySelfR L a d srcS dstS hdstS)
    (fun d => TensorRingOps.tensorAxpySelf a d srcS dstS hdstS hdisS) sinkV

end

end NumLean.Tests.KernelLang.Host.SelfGer

open NumLean.Tests.KernelLang.Host.SelfGer NumLean.KernelLang in
/-- The timing program. The second argument chooses the table: `self`, `ger`, or both. -/
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 5
  let what := (args.drop 1).headD "all"
  if what == "self" || what == "all" then
    for n in [1000, 10000, 100000, 1000000, 10000000] do
      self "Float32" Float.toFloat32 Float32.toFloat axpySelfN.host32 Host.codes32 reps n
      self "Float64" id id axpySelfN.host64 Host.codes64 reps n
