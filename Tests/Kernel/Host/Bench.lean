module

public import NumLean
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# Timings of the compiled operations on the host

Not a test: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.Bench [REPS [overhead]]` builds and runs it. One thread. For
`Float32` and `Float64`:

* `axpy`: `Host.Ops.axpyR` (the family `axpyN`, in place, on a tensor that only the loop holds) against NumLean's
  `TensorRingOps.tensorAxpy` (the generic instance), for row-major layouts of one axis;
* `dot`: `Host.Ops.dotR` (lanes and a halving tree) against NumLean's `TensorRingOps.tensorDot`;
* `gemm`: `Host.Ops.gemmNewFast` (two gathers, the register-blocked kernel, the scaling in place) against
  NumLean's `TensorRingOps.tensorGemmNew`, for `n x n` matrices.

Every row is the best of `REPS` measurements (default 5); a measurement of a small size is the time of a loop of
calls divided by their number. The results of the kernels differ in bits from NumLean's generic operations (the
kernels fuse and reorder), so nothing is compared here.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.Bench

open NumLean.KernelLang NumLean NumLean.Tensor

/-- The time of `iters` runs of `f` from `init`, in nanoseconds per run: the best of `reps` measurements. -/
@[specialize] def timeLoop {α : Type} (reps iters : Nat) (init : α) (f : α → α) (sink : α → Float) : IO (Float × Float) := do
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

/-- The number of calls of a measurement for a problem of `work` scalar operations. -/
def itersFor (work : Nat) : Nat := max 1 (min 200000 (20000000 / max 1 work))

/-- A rate with two decimals. -/
def showG (x : Float) : String :=
  let n := (x * 100).round.toUInt64.toNat
  s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"

/-- A time in a readable unit. -/
def showNs (t : Float) : String :=
  let f (x : Float) : String :=
    let n := (x * 10).round.toUInt64.toNat
    s!"{n / 10}.{n % 10}"
  if t < 1e3 then s!"{f t} ns" else if t < 1e6 then s!"{f (t / 1e3)} us" else s!"{f (t / 1e6)} ms"

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [TensorRingOps Rs R]

/-- Data. -/
@[specialize] def mk (ofFloat : Float → R) (n seed : Nat) : R^[n] :=
  Tensor.ofFn fun i => ofFloat ((Float.ofNat (((i.val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001)

/-- `axpy` at one size. -/
@[specialize] def axpy (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.LibCodes R) (reps n : Nat) :
    IO Unit := do
  let shape : Shape _ := h(n)
  let row : Layout shape h(n) := Layout.rowMajor shape
  have hrow : row.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap shape
  let x : R^[n] := mk ofFloat n 1
  let a : R := ofFloat 0.001
  let iters := itersFor n
  let sink (y : R^[n]) : Float := if h : 0 < n then toFloat y[(⟨0, h⟩ : Fin n)] else 0
  let (tk, s1) ← timeLoop reps iters (mk ofFloat n 2) (fun y => Host.Ops.axpyR L a x row y row hrow) sink
  let (tn, s2) ← timeLoop reps iters (mk ofFloat n 2) (fun y => TensorRingOps.tensorAxpy a x row y row hrow) sink
  IO.println s!"axpy {name} n = {n}: compiled kernel {showNs tk}, NumLean {showNs tn}   (checksums {s1} {s2})"

/-- `dot` at one size. -/
@[specialize] def dot (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.LibCodes R) (reps n : Nat) :
    IO Unit := do
  let shape : Shape _ := h(n)
  let row : Layout shape h(n) := Layout.rowMajor shape
  let x : R^[n] := mk ofFloat n 1
  let y : R^[n] := mk ofFloat n 2
  let G := reduceGroups n
  let iters := itersFor n
  let (tk, s1) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.dotR L G x row y row (zeros G) (zeros 1))[(0 : Fin 1)]) id
  let (tn, s2) ← timeLoop reps iters (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorDot x row y row)) id
  IO.println s!"dot {name} n = {n}: compiled kernel {showNs tk}, NumLean {showNs tn}   (checksums {s1} {s2})"

/-- `gemm` at one size: `n x n` matrices. -/
@[specialize] def gemm (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.LibCodes R) (reps n : Nat)
    (numlean : Bool) : IO Unit := do
  let (bs, is, js, ks) := (h(1), h(n), h(n), h(n))
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let A : R^[an] := mk ofFloat an 3
  let B : R^[bn] := mk ofFloat bn 4
  let amap : Layout (bs.prod (is.prod ks)) h(an) := Layout.rowMajor _
  let bmap : Layout (bs.prod (ks.prod js)) h(bn) := Layout.rowMajor _
  let alpha : R := ofFloat 1.0
  let iters := itersFor (n * n * n)
  let gf (t : Float) : Float := 2.0 * (n * n * n).toFloat / t
  let (tk, s1) ← timeLoop reps iters (0 : Float)
    (fun acc =>
      let P := Host.Ops.gemmNewFast L alpha A amap B bmap (zeros _)
      acc + (if h : 0 < (bs.prod (is.prod js)).numel then toFloat P[(⟨0, h⟩ : Fin _)] else 0)) id
  if numlean then
    let (tn, s2) ← timeLoop reps iters (0 : Float)
      (fun acc =>
        let P : R^[(bs.prod (is.prod js)).numel] := TensorRingOps.tensorGemmNew false false alpha A amap B bmap
        acc + (if h : 0 < (bs.prod (is.prod js)).numel then toFloat P[(⟨0, h⟩ : Fin _)] else 0)) id
    IO.println s!"gemm {name} n = {n}: compiled kernel {showNs tk} ({showG (gf tk)} GFLOP/s), NumLean {showNs tn} ({showG (gf tn)} GFLOP/s)   (checksums {s1} {s2})"
  else
    IO.println s!"gemm {name} n = {n}: compiled kernel {showNs tk} ({showG (gf tk)} GFLOP/s)   (checksum {s1})"

/-- The test of a launch of the compiled code of `k`. -/
@[specialize] def testOf {k : Kernel} (c : Host.Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (o m : Nat) : Host.Verdict :=
  match k, c, params, ins with
  | _, ⟨c, rfl⟩, params, ins => (c.plan ()).test c.k params ins gdims o m

/-- **The fixed cost of a launch**, on 4 scalars: `Host.Ops.scalAll` (one launch of the store kernel `scalS`
with literal parameters: the test of the launch, the arguments, the C), the test of that launch alone, and
`Host.Ops.axpyR` (the same kind of launch after the normalisation of the axes of two layouts). -/
@[specialize] def overhead (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.LibCodes R)
    (reps : Nat) : IO Unit := do
  let n := 4 + (← IO.rand 0 0)
  let a : R := ofFloat 1.0001
  let iters := 1000000
  let sink (y : R^[n]) : Float := if h : 0 < n then toFloat y[(⟨0, h⟩ : Fin n)] else 0
  let (t1, _) ← timeLoop reps iters (mk ofFloat n 2) (fun y => Host.Ops.scalAll L a y) sink
  let y0 : R^[n] := mk ofFloat n 3
  let (t2, v) ← timeLoop reps iters (0 : Nat)
    (fun acc =>
      acc + (if testOf L.scalS (a, (((acc % 1 : Nat) : Int), ((1 : Int), ()))) (AnyBuf.ofTensor y0, ()) [n] 0 n == .i32In
        then 1 else 0))
    Nat.toFloat
  IO.println s!"overhead {name}: one launch of scalS on 4 scalars {showNs t1}; its test alone {showNs t2} ({(v / reps.toFloat).toUInt64} of {iters} launches without bounds tests)"

/-- All the timings at one precision. -/
@[specialize] def all (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.LibCodes R) (reps : Nat) :
    IO Unit := do
  overhead name ofFloat toFloat L reps
  for n in [4, 1000, 100000, 10000000] do
    axpy name ofFloat toFloat L reps n
  for n in [4, 1000, 100000, 10000000] do
    dot name ofFloat toFloat L reps n
  for n in [4, 16, 64, 288, 1000] do
    gemm name ofFloat toFloat L reps n (decide (n ≤ 288))

end

end NumLean.Tests.KernelLang.Host.Bench

open NumLean.Tests.KernelLang.Host.Bench in
/-- The timing program. `overhead` as the second argument: the fixed cost of a launch only. -/
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 5
  if args.drop 1 == ["overhead"] then
    overhead "Float32" Float.toFloat32 Float32.toFloat NumLean.KernelLang.Host.codes32 reps
    overhead "Float64" id id NumLean.KernelLang.Host.codes64 reps
  else
    all "Float32" Float.toFloat32 Float32.toFloat NumLean.KernelLang.Host.codes32 reps
    all "Float64" id id NumLean.KernelLang.Host.codes64 reps
