module

public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.GemmFast
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# Timings of the matrix product by tiles on the host

Not a test: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.GemmTileBench [REPS [MAXGENERIC [small N…]]]` builds and
runs it. One
thread. For `Float32` and `Float64`, `n x n` matrices with `n = 4, 16, 64, 288, 1000, 2000`, row-major layouts, a
fresh product:

* `Host.gemmNewTile` (`Host/GemmFast.lean`: tiles, operands not gathered);
* the same with the first operand through a column-major layout (one gather more);
* `Host.Ops.gemmNewFast` (two gathers, the register-blocked kernel `gemmRegStd`, the scaling in place);
* NumLean's generic `TensorRingOps.tensorGemmNew`, for `n` up to `MAXGENERIC` (default 1000).

Every row is the best of `REPS` measurements (default 5); a measurement of a small size is the time of a loop of
calls divided by their number. OpenBLAS on the same sizes and data: `Tests/Kernel/Host/GemmTileOpenBLAS.c`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.GemmTileBench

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
    let n := (x * 100).round.toUInt64.toNat
    s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"
  if t < 1e3 then s!"{f t} ns" else if t < 1e6 then s!"{f (t / 1e3)} us" else s!"{f (t / 1e6)} ms"

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [TensorRingOps Rs R]

/-- Data. -/
@[specialize] def mk (ofFloat : Float → R) (n seed : Nat) : R^[n] :=
  Tensor.ofFn fun i => ofFloat ((Float.ofNat (((i.val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001)

/-- The products at one size: `n x n` matrices. -/
@[specialize] def gemm (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.TileCodes R)
    (reps n : Nat) (generic : Bool) : IO Unit := do
  let (bs, is, js, ks) := (h(1), h(n), h(n), h(n))
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let A : R^[an] := mk ofFloat an 3
  let B : R^[bn] := mk ofFloat bn 4
  let amap : Layout (bs.prod (is.prod ks)) h(an) := Layout.rowMajor _
  let acol : Layout (bs.prod (is.prod ks)) h(an) := Layout.colMajor _
  let bmap : Layout (bs.prod (ks.prod js)) h(bn) := Layout.rowMajor _
  let alpha : R := ofFloat 1.0
  let iters := itersFor (n * n * n)
  let gf (t : Float) : Float := 2.0 * (n * n * n).toFloat / t
  let first (P : R^[(bs.prod (is.prod js)).numel]) : Float :=
    if h : 0 < (bs.prod (is.prod js)).numel then toFloat P[(⟨0, h⟩ : Fin _)] else 0
  let (tt, s1) ← timeLoop reps iters (0 : Float) (fun acc => acc + first (Host.gemmNewTile L alpha A amap B bmap)) id
  let (tc, s2) ← timeLoop reps iters (0 : Float) (fun acc => acc + first (Host.gemmNewTile L alpha A acol B bmap)) id
  let (tr, s3) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + first (Host.Ops.gemmNewFast L.lib alpha A amap B bmap (KernelLang.zeros _))) id
  let mut line := s!"gemm {name} n = {n}: tiles {showNs tt} ({showG (gf tt)} GFLOP/s), tiles with a column-major operand {showNs tc} ({showG (gf tc)}), gemmRegStd {showNs tr} ({showG (gf tr)})"
  let mut sums := s!"{s1} {s2} {s3}"
  if generic then
    let (tn, s4) ← timeLoop reps (max 1 (iters / 4)) (0 : Float)
      (fun acc => acc + first (TensorRingOps.tensorGemmNew false false alpha A amap B bmap)) id
    line := line ++ s!", NumLean tensorGemmNew {showNs tn} ({showG (gf tn)})"
    sums := sums ++ s!" {s4}"
  IO.println (line ++ s!"   (checksums {sums})")

/-- All the timings at one precision. -/
@[specialize] def all (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.TileCodes R)
    (reps maxGeneric : Nat) : IO Unit := do
  for n in [4, 16, 64, 288, 1000, 2000] do
    gemm name ofFloat toFloat L reps n (decide (n ≤ maxGeneric))

end

end NumLean.Tests.KernelLang.Host.GemmTileBench

open NumLean.Tests.KernelLang.Host.GemmTileBench NumLean.KernelLang in
/-- The timing program. A third argument `small` runs the tiles `small` in the place of the tiles `big` (to
compare the two sizes of tile on one size of matrix), on the sizes that follow it. -/
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 5
  let maxGeneric := ((args.drop 1).head?.bind String.toNat?).getD 1000
  if (args.drop 2).head? == some "small" then
    let L := Host.tiles32
    let D := Host.tiles64
    for n in (args.drop 3).filterMap String.toNat? do
      gemm "Float32, tiles big" Float.toFloat32 Float32.toFloat L reps n false
      gemm "Float32, tiles small" Float.toFloat32 Float32.toFloat { L with big := L.small } reps n false
      gemm "Float64, tiles big" id id D reps n false
      gemm "Float64, tiles small" id id { D with big := D.small } reps n false
  else
    all "Float32" Float.toFloat32 Float32.toFloat Host.tiles32 reps maxGeneric
    all "Float64" id id Host.tiles64 reps maxGeneric
