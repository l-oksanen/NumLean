module

public import NumLean
public import Tests.Kernel.Host.DirectIR
public import NumLean.Kernel.Host.Lib

/-!
# The fixed cost of a launch on the operands themselves

Not a test: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.DirectMain` times `directScal` and `directAxpy`
(`Tests/Kernel/Host/DirectIR.lean`) on `n` scalars against the launches through the tuples (`Host.Ops.scalAll`)
and NumLean's generic instance.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor

/-- The time of `iters` runs of `f` from `init`, in nanoseconds per run: the best of `reps` measurements. -/
@[specialize] def timeLoopD {α : Type} (reps iters : Nat) (init : α) (f : α → α) (sink : α → Float) : IO (Float × Float) := do
  let mut best : Float := 1e30
  let mut acc : Float := 0
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    let mut x := init
    for _ in [0:iters] do
      x := f x
    acc := acc + sink x
    let t1 ← IO.monoNanosNow
    let dt := (t1 - t0).toFloat / iters.toFloat
    if dt < best then best := dt
  pure (best, acc)

end NumLean.Tests.KernelLang.Host

/-! The reference of this file is NumLean's generic loops. They are named here, at a priority above the instances
of the float scalars (`KernelLang.Host.tensorRingOpsAuto32`, `tensorRingOpsAuto64`: the dispatch between these
loops and the compiled kernels), so that `TensorRingOps.…` below is the generic loop at every size. -/

local instance (priority := high) genericLoops32 : NumLean.TensorRingOps (NumLean.Buffer Float32) Float32 :=
  NumLean.instTensorRingOpsOfArrayType

local instance (priority := high) genericLoops64 : NumLean.TensorRingOps (NumLean.Buffer Float) Float :=
  NumLean.instTensorRingOpsOfArrayType

open NumLean.Tests.KernelLang.Host NumLean NumLean.Tensor NumLean.KernelLang in
/-- The timing program. -/
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 4 + (← IO.rand 0 0)
  let iters := 20000000 / (n + 16)
  let mk (s : Nat) : Float64^[n] := Tensor.ofFn fun i => (Float.ofNat ((i.val * 7 + s) % 13)) * 0.01
  let sink (y : Float64^[n]) : Float := if h : 0 < n then y[(⟨0, h⟩ : Fin n)] else 0
  let x := mk 3
  let row : Layout h(n) h(n) := Layout.rowMajor h(n)
  have hrow : row.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap h(n)
  let (t1, s1) ← timeLoopD 5 iters (mk 1) (fun y => directScal 1.0001 y) sink
  let (t2, s2) ← timeLoopD 5 iters (mk 1) (fun y => Host.Ops.scalAll Host.codes64 1.0001 y) sink
  let (t3, s3) ← timeLoopD 5 iters (mk 1) (fun y => TensorRingOps.tensorScal 1.0001 y row hrow) sink
  IO.println s!"scal n = {n}: direct {t1} ns, tuples {t2} ns, generic {t3} ns ({s1} {s2} {s3})"
  let (t1, s1) ← timeLoopD 5 iters (mk 1) (fun y => directAxpy 0.001 0 1 0 1 x y n) sink
  let (t2, s2) ← timeLoopD 5 iters (mk 1) (fun y => Host.Ops.axpyR Host.codes64 0.001 x row y row hrow) sink
  let (t3, s3) ← timeLoopD 5 iters (mk 1) (fun y => TensorRingOps.tensorAxpy 0.001 x row y row hrow) sink
  IO.println s!"axpy n = {n}: direct {t1} ns, tuples {t2} ns, generic {t3} ns ({s1} {s2} {s3})"
