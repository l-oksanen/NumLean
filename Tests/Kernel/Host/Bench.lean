module

public import NumLean
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# Timings of the compiled operations on the host

Not a test: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.Bench [REPS [overhead | small | quick | table]]` builds and runs it. One
thread. `quick` is `small` at `Float64` and `n = 4` only. With `small`: **every method of `TensorRingOps`** at the sizes `n = 1, 4, 16, 64, 1000` (vectors of `n`
entries, matrices `n x n`), the compiled kernels (`Host.tensorRingOps L`) against NumLean's generic instance,
through row-major layouts: the per-call overhead of a compiled operation. Otherwise, for `Float32` and `Float64`:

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
  | _, ⟨c, rfl⟩, params, ins => c.test params ins gdims o m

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
  -- the arguments of the launch are built once: the loop is the test alone
  let params : Env R scalS.toKernel.sig.params := (a, (((n - 4 : Nat) : Int), ((1 : Int), ())))
  let ins : Ins R scalS.toKernel.sig.bufs := (AnyBuf.ofTensor y0, ())
  let gdims := [n]
  let (t2, v) ← timeLoop reps iters (0 : Nat)
    (fun acc => acc + (if testOf L.scalS params ins gdims 0 n == .i32In then 1 else 0)) Nat.toFloat
  -- the same with the arguments built at every launch, as an operation does
  let (t3, _) ← timeLoop reps iters (0 : Nat)
    (fun acc =>
      acc + (if testOf L.scalS (a, (((acc % 1 : Nat) : Int), ((1 : Int), ()))) (AnyBuf.ofTensor y0, ()) [n] 0 n == .i32In
        then 1 else 0))
    Nat.toFloat
  IO.println s!"overhead {name}: one launch of scalS on 4 scalars {showNs t1}; its test alone {showNs t2}, with the tuples of its arguments built {showNs t3} ({(v / reps.toFloat).toUInt64} of {iters} launches without bounds tests)"

end

/-- The two halves of a tensor do not meet. -/
theorem halves_disjoint (n : Nat) :
    Disjoint (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega)).range
      (Layout.contiguous1D (len := n) (n := 2 * n) n (by omega)).range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg HTuple.toScalar hj
  have hi : i.val.toScalar < n := by simpa using i.isLt
  simp only [FinHTupleMap.Lemmas.eval_contiguous1D] at h
  simp at h
  omega

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [TensorRingOps Rs R]

/-- A `TensorRingOps` that is not found as an instance: the structure of the compiled kernels, next to the
generic instance. -/
structure Boxed (Rs R : Type) [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] where
  /-- The structure. -/
  ops : TensorRingOps Rs R

/-- One row of the table of small sizes: the compiled kernel `fk` against NumLean's generic instance `fn`, both
from `init`. -/
@[specialize] def row {α : Type} (op name : String) (n reps iters : Nat) (init : Unit → α) (fk fn : α → α)
    (sink : α → Float) : IO Unit := do
  let (tk, s1) ← timeLoop reps iters (init ()) fk sink
  let (tn, s2) ← timeLoop reps iters (init ()) fn sink
  IO.println s!"{op} {name} n = {n}: compiled kernel {showNs tk}, NumLean {showNs tn}, ratio {showG (tk / tn)}   (checksums {s1} {s2})"

/-- **Every method of `TensorRingOps` at one small size**: vectors of `n` entries and matrices `n x n`, through
row-major layouts; `K` is the structure of the compiled kernels. The updates run in place on a tensor that only
the loop holds. -/
@[specialize] def small (name : String) (ofFloat : Float → R) (toFloat : R → Float) (KB : Boxed Rs R)
    (reps n : Nat) (mats : Bool := true) (gemmMax : Nat := 64) (gemmOnly : Bool := false) : IO Unit := do
  let n := n + (← IO.rand 0 0)
  let row1 : Layout h(n) h(n) := Layout.rowMajor h(n)
  have hrow1 : row1.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap h(n)
  let x : R^[n] := mk ofFloat n 1
  let y : R^[n] := mk ofFloat n 2
  let ones : R^[n] := Tensor.ofFn fun _ => ofFloat 1.0
  let a : R := ofFloat 0.001
  let it := itersFor (8 * n)
  let sinkV {m : Nat} (y : R^[m]) : Float := if h : 0 < m then toFloat y[(⟨0, h⟩ : Fin m)] else 0
  if !gemmOnly then
   do
   row "sum" name n reps it (fun _ => (0 : Float)) (fun acc => acc + toFloat (KB.ops.tensorSum x row1))
     (fun acc => acc + toFloat (TensorRingOps.tensorSum x row1)) id
   row "dot" name n reps it (fun _ => (0 : Float)) (fun acc => acc + toFloat (KB.ops.tensorDot x row1 y row1))
     (fun acc => acc + toFloat (TensorRingOps.tensorDot x row1 y row1)) id
   row "axpy" name n reps it (fun _ => mk ofFloat n 2) (fun y => KB.ops.tensorAxpy a x row1 y row1 hrow1)
     (fun y => TensorRingOps.tensorAxpy a x row1 y row1 hrow1) sinkV
   row "scal" name n reps it (fun _ => mk ofFloat n 2) (fun y => KB.ops.tensorScal (ofFloat 1.0001) y row1 hrow1)
     (fun y => TensorRingOps.tensorScal (ofFloat 1.0001) y row1 hrow1) sinkV
   row "mul" name n reps it (fun _ => mk ofFloat n 2) (fun y => KB.ops.tensorMul ones row1 y row1 hrow1)
     (fun y => TensorRingOps.tensorMul ones row1 y row1 hrow1) sinkV
   -- `data[n + i] := a * data[i] + data[n + i]`
   let src : Layout h(n) h(2 * n) := Layout.contiguous1D 0 (by omega)
   let dst : Layout h(n) h(2 * n) := Layout.contiguous1D n (by omega)
   have hdst : dst.Injective := FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)
   have hdis : Disjoint src.range dst.range := halves_disjoint n
   row "axpySelf" name n reps it (fun _ => mk ofFloat (2 * n) 5) (fun d => KB.ops.tensorAxpySelf a d src dst hdst hdis)
     (fun d => TensorRingOps.tensorAxpySelf a d src dst hdst hdis) sinkV
  -- matrices `n x n`
  if mats then
   do
   let an := (h(n).prod h(n)).numel
   let A : R^[an] := mk ofFloat an 3
   let amap : Layout (h(n).prod h(n)) h(an) := Layout.rowMajor _
   have hamap : amap.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
   let itM := itersFor (8 * n * n)
   row "gemv" name n reps itM (fun _ => mk ofFloat n 2)
     (fun y => KB.ops.tensorGemv false a (some (ofFloat 0.5)) A amap x row1 y row1 hrow1)
     (fun y => TensorRingOps.tensorGemv false a (some (ofFloat 0.5)) A amap x row1 y row1 hrow1) sinkV
   row "gemvNew" name n reps itM (fun _ => (0 : Float))
     (fun acc => acc + sinkV (KB.ops.tensorGemvNew false a A amap x row1))
     (fun acc => acc + sinkV (TensorRingOps.tensorGemvNew false a A amap x row1)) id
   row "ger" name n reps itM (fun _ => mk ofFloat an 3) (fun A => KB.ops.tensorGer a x row1 y row1 A amap hamap)
     (fun A => TensorRingOps.tensorGer a x row1 y row1 A amap hamap) sinkV
  -- products of `n x n` matrices, without a batch
  if n ≤ gemmMax then
    let (bs, is, js, ks) := ((HTuple.unit : Shape .unit), h(n), h(n), h(n))
    let pn := (bs.prod (is.prod ks)).numel
    let qn := (bs.prod (ks.prod js)).numel
    let cn := (bs.prod (is.prod js)).numel
    let PA : R^[pn] := mk ofFloat pn 3
    let PB : R^[qn] := mk ofFloat qn 4
    let pmap : Layout (bs.prod (is.prod ks)) h(pn) := Layout.rowMajor _
    let qmap : Layout (bs.prod (ks.prod js)) h(qn) := Layout.rowMajor _
    let cmap : Layout (bs.prod (is.prod js)) h(cn) := Layout.rowMajor _
    have hcmap : cmap.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
    let itP := itersFor (8 * n * n * n)
    row "gemm" name n reps itP (fun _ => mk ofFloat cn 6)
      (fun C => KB.ops.tensorGemm false false a (some (ofFloat 0.5)) PA pmap PB qmap C cmap hcmap)
      (fun C => TensorRingOps.tensorGemm false false a (some (ofFloat 0.5)) PA pmap PB qmap C cmap hcmap) sinkV
    row "gemmNew" name n reps itP (fun _ => (0 : Float))
      (fun acc => acc + sinkV (KB.ops.tensorGemmNew false false a PA pmap PB qmap))
      (fun acc => acc + sinkV (TensorRingOps.tensorGemmNew false false a PA pmap PB qmap : R^[cn])) id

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

/-! The reference of this file is NumLean's generic loops. They are named here, at a priority above the instances
of the float scalars (`KernelLang.Host.tensorRingOpsAuto32`, `tensorRingOpsAuto64`: the dispatch between these
loops and the compiled kernels), so that `TensorRingOps.…` below is the generic loop at every size. -/

local instance (priority := high) genericLoops32 : NumLean.TensorRingOps (NumLean.Buffer Float32) Float32 :=
  NumLean.instTensorRingOpsOfArrayType

local instance (priority := high) genericLoops64 : NumLean.TensorRingOps (NumLean.Buffer Float) Float :=
  NumLean.instTensorRingOpsOfArrayType

open NumLean.Tests.KernelLang.Host.Bench in
/-- The timing program. `overhead` as the second argument: the fixed cost of a launch only. -/
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 5
  if args.drop 1 == ["overhead"] then
    overhead "Float32" Float.toFloat32 Float32.toFloat NumLean.KernelLang.Host.codes32 reps
    overhead "Float64" id id NumLean.KernelLang.Host.codes64 reps
  else if args.drop 1 == ["quick"] then
    overhead "Float64" id id NumLean.KernelLang.Host.codes64 reps
    small "Float64" id id ⟨NumLean.KernelLang.Host.tensorRingOps64⟩ reps 4
  else if args.drop 1 == ["table"] then
    for n in [4, 64, 1000, 100000, 10000000] do
      small "Float32" Float.toFloat32 Float32.toFloat ⟨NumLean.KernelLang.Host.tensorRingOps32⟩ reps n (decide (n ≤ 1000)) 0
      small "Float64" id id ⟨NumLean.KernelLang.Host.tensorRingOps64⟩ reps n (decide (n ≤ 1000)) 0
    for n in [64, 288, 1000] do
      small "Float32" Float.toFloat32 Float32.toFloat ⟨NumLean.KernelLang.Host.tensorRingOps32⟩ reps n false 1000 true
      small "Float64" id id ⟨NumLean.KernelLang.Host.tensorRingOps64⟩ reps n false 1000 true
  else if args.drop 1 == ["small"] then
    overhead "Float32" Float.toFloat32 Float32.toFloat NumLean.KernelLang.Host.codes32 reps
    overhead "Float64" id id NumLean.KernelLang.Host.codes64 reps
    for n in [1, 4, 16, 64, 1000] do
      small "Float32" Float.toFloat32 Float32.toFloat ⟨NumLean.KernelLang.Host.tensorRingOps32⟩ reps n
    for n in [1, 4, 16, 64, 1000] do
      small "Float64" id id ⟨NumLean.KernelLang.Host.tensorRingOps64⟩ reps n
  else
    all "Float32" Float.toFloat32 Float32.toFloat NumLean.KernelLang.Host.codes32 reps
    all "Float64" id id NumLean.KernelLang.Host.codes64 reps
