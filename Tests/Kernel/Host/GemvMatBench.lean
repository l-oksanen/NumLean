module

public import NumLean.Interface.Host
public import NumLean.Kernel.Host.GemvMat
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# Timings of the matrix-vector product of a matrix through layouts, on the host

Not a test: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.GemvMatBench [REPS [N …]]` builds and runs it (`REPS`:
the measurements per row, default 5; `N …`: the sizes, default `16 64 288 1000 2000`). One thread.

For `Float32` and `Float64`, for matrices of `n x n` and three layouts:

* `row-major`: the matrix and the vectors row-major from position `0`;
* `column-major`: the matrix through its column-major layout (the transpose of a row-major matrix);
* `strided`: a sub-matrix of a row-major matrix of `(2 n + 1) x (3 n + 2)` (the rows from `1` by `2`, the columns
  from `2` by `3`), `x` every second entry of a vector from `3`, `y` every third entry of a vector from `1`;

and two operations:

* `gemvNew` (the fresh product `alpha * A x`): `Host.Ops.gemvNewM` (new) against `Host.Ops.gemvNewC` (old) and
  NumLean's `TensorRingOps.tensorGemvNew` (the generic instance);
* `gemv` (`y := alpha A x + beta y`, in place on a `y` that only the loop holds): `Host.Ops.gemvM` (new) against
  `Host.Ops.gemvC` (old) and `TensorRingOps.tensorGemv`.

Every row is the best of `REPS` measurements; a measurement is the time of a loop of calls divided by their
number. A call includes what a method of `TensorRingOps` does around the launches: the tensor of zeros, the tests
of the launches. The new and the old compiled forms compute the same bits; the generic instance adds in another
order. For a matrix the new `gemvNew` is one launch (the old one: a gather, the rows, the scaling) and the new
`gemv` with `beta` two (the old one: a gather, the rows, the scaling, the store).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.GemvMatBench

open NumLean.KernelLang NumLean NumLean.Tensor

/-- The time of `iters` runs of `f` from `init`, in nanoseconds per run: the best of `reps` measurements. -/
@[specialize] def timeLoop {α : Type} (reps iters : Nat) (init : Unit → α) (f : α → α) (sink : α → Float) :
    IO (Float × Float) := do
  let mut best : Float := 1e30
  let mut acc : Float := 0
  for _ in [0:reps] do
    let mut x := init ()
    let t0 ← IO.monoNanosNow
    for _ in [0:iters] do
      x := f x
    acc := acc + sink x
    let t1 ← IO.monoNanosNow
    let dt := (t1 - t0).toFloat / iters.toFloat
    if dt < best then best := dt
  pure (best, acc)

/-- The number of calls of a measurement for a problem of `work` scalar operations. -/
def itersFor (work : Nat) : Nat := max 2 (min 200000 (20000000 / max 1 work))

/-- A time in a readable unit. -/
def showNs (t : Float) : String :=
  let f (x : Float) : String :=
    let n := (x * 100).round.toUInt64.toNat
    s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"
  if t < 1e3 then s!"{f t} ns" else if t < 1e6 then s!"{f (t / 1e3)} us" else s!"{f (t / 1e6)} ms"

/-- A ratio with two decimals. -/
def showR (x : Float) : String :=
  let n := (x * 100).round.toUInt64.toNat
  s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [TensorRingOps Rs R]

/-- Data. -/
@[specialize] def mk (ofFloat : Float → R) (n seed : Nat) : R^[n] :=
  Tensor.ofFn fun i => ofFloat ((Float.ofNat (((i.val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001)

/-- The two operations for one layout of the matrix and of the vectors. -/
@[specialize] def one (name lname : String) (ofFloat : Float → R) (toFloat : R → Float) (M : Host.MatCodes R)
    (L : Host.LibCodes R) (C : Host.ChunkCodes R) (reps : Nat) {I K an xn yn : Nat} (amap : Layout h(I, K) h(an))
    (xmap : Layout h(K) h(xn)) (ymap : Layout h(I) h(yn)) (hy : ymap.Injective) : IO Unit := do
  let A : R^[an] := mk ofFloat an 3
  let x : R^[xn] := mk ofFloat xn 4
  let alpha : R := ofFloat (1.0 / (4.0 * (Float.ofNat (max 1 K))))
  let beta : R := ofFloat 0.5
  let iters := itersFor (I * K)
  let at0 {m : Nat} (P : R^[m]) : Float := if h : 0 < m then toFloat P[(⟨0, h⟩ : Fin m)] else 0
  let (tm, s0) ← timeLoop reps iters (fun _ => (0 : Float))
    (fun acc => acc + at0 (Host.Ops.gemvNewM M L C alpha A amap x xmap (zeros _))) id
  let (tc, s1) ← timeLoop reps iters (fun _ => (0 : Float))
    (fun acc => acc + at0 (Host.Ops.gemvNewC L C alpha A amap x xmap (zeros _))) id
  let (tn, s2) ← timeLoop reps iters (fun _ => (0 : Float))
    (fun acc => acc + at0 (TensorRingOps.tensorGemvNew false alpha A amap x xmap)) id
  IO.println s!"gemvNew {name} n = {K} {lname}: new {showNs tm}, old {showNs tc}, NumLean {showNs tn}, new/NumLean {showR (tm / tn)}, old/NumLean {showR (tc / tn)}   (checksums {s0 / iters.toFloat} {s1 / iters.toFloat} {s2 / iters.toFloat})"
  let (um, r0) ← timeLoop reps iters (fun _ => mk ofFloat yn 5)
    (fun y => Host.Ops.gemvM M L C alpha (some beta) A amap x xmap y ymap hy (zeros _)) at0
  let (uc, r1) ← timeLoop reps iters (fun _ => mk ofFloat yn 5)
    (fun y => Host.Ops.gemvC L C alpha (some beta) A amap x xmap y ymap hy (zeros _)) at0
  let (un, r2) ← timeLoop reps iters (fun _ => mk ofFloat yn 5)
    (fun y => TensorRingOps.tensorGemv false alpha (some beta) A amap x xmap y ymap hy) at0
  IO.println s!"gemv    {name} n = {K} {lname}: new {showNs um}, old {showNs uc}, NumLean {showNs un}, new/NumLean {showR (um / un)}, old/NumLean {showR (uc / un)}   (checksums {r0} {r1} {r2})"

/-- The three layouts at one size. -/
@[specialize] def size (name : String) (ofFloat : Float → R) (toFloat : R → Float) (M : Host.MatCodes R)
    (L : Host.LibCodes R) (C : Host.ChunkCodes R) (reps n : Nat) : IO Unit := do
  let n := n + (← IO.rand 0 0)
  let arow : Layout h(n, n) h(h(n, n).numel) := Layout.rowMajor _
  let acol : Layout h(n, n) h(h(n, n).numel) := Layout.colMajor _
  let sub : FinHTupleMap h(n, n) h(2 * n + 1, 3 * n + 2) :=
    (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 1 2 ⟨by omega, by decide⟩).pair
      (FinHTupleMap.strided1D (len := n) (n := 3 * n + 2) 2 3 ⟨by omega, by decide⟩)
  let asub : Layout h(n, n) h(h(2 * n + 1, 3 * n + 2).numel) := sub.linearizeRowMajor
  let xrow : Layout h(n) h(h(n).numel) := Layout.rowMajor _
  let xstr : Layout h(n) h(2 * n + 3) := FinHTupleMap.strided1D 3 2 ⟨by omega, by decide⟩
  let yrow : Layout h(n) h(h(n).numel) := Layout.rowMajor _
  let ystr : Layout h(n) h(3 * n + 1) := FinHTupleMap.strided1D 1 3 ⟨by omega, by decide⟩
  have hyrow : yrow.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  have hystr : ystr.Injective := FinHTupleMap.Lemmas.injective_strided1D _ _ _
  one name "row-major" ofFloat toFloat M L C reps arow xrow yrow hyrow
  one name "column-major" ofFloat toFloat M L C reps acol xrow yrow hyrow
  one name "strided" ofFloat toFloat M L C reps asub xstr ystr hystr

end

end NumLean.Tests.KernelLang.Host.GemvMatBench

open NumLean.Tests.KernelLang.Host.GemvMatBench in
/-- The timing program of the matrix-vector product of a matrix: `REPS`, then the sizes. -/
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 5
  let ns := match (args.drop 1).filterMap String.toNat? with
    | [] => [16, 64, 288, 1000, 2000]
    | l => l
  for n in ns do
    size "Float32" Float.toFloat32 Float32.toFloat NumLean.KernelLang.Host.matCodes32 NumLean.KernelLang.Host.codes32
      NumLean.KernelLang.Host.chunkCodes32 reps n
  for n in ns do
    size "Float64" id id NumLean.KernelLang.Host.matCodes64 NumLean.KernelLang.Host.codes64
      NumLean.KernelLang.Host.chunkCodes64 reps n
