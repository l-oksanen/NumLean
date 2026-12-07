/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean.Storage.Buffer
import NumLean.Storage.BufferLemmas
import NumLean.Storage.Buffer.Ops
import NumLean.Storage.Buffer.OpsLemmas
import NumLean.Storage.Internal.BufferOps
import NumLean.Storage.Buffer.Build
import NumLean.Storage.Buffer.BuildLemmas
import NumLean.Storage.Internal.BufferBuild
import NumLean.Storage.Internal.BufferBuildMap
import NumLean.Storage.Internal.BufferBuildBlocks
import NumLean.Interface.Host.Buffer
import NumLean.Storage.ByteRepr.Instances

/-!
Element loops on `Buffer Float` against `FloatArray`: sum and axpy `y[i] := a * x[i] + y[i]`.
Also the real axpy on `Buffer Complex64` against the same loop on a `FloatArray` holding `re, im`
interleaved (the byte layout of `Buffer Complex64`), which checks the composed `uread`/`uwrite` of
`Complex64`.

Both storages use the same loop with a `USize` index and `uget`/`uset`; the accumulator and the
output are exclusive. The data is initialised outside the timed region.
-/

open NumLean

namespace Benchmarks.BufferBenchmark

theorem size_uset_floatArray (y : FloatArray) (i : USize) (v : Float) (h : i.toNat < y.size) :
    (y.uset i v h).size = y.size := by
  cases y
  simp [FloatArray.uset, FloatArray.size, Array.uset]
  exact Array.size_set ..

/-! ### Loops -/

partial def sumBuf (xs : Buffer Float) (n : USize) (hn : n.toNat ≤ xs.size) (i : USize)
    (acc : Float) : Float :=
  if h : i < n then
    have hi := USize.lt_iff_toNat_lt.mp h
    sumBuf xs n hn (i + 1) (acc + Buffer.uget xs i (by omega))
  else acc

partial def sumFA (xs : FloatArray) (n : USize) (hn : n.toNat ≤ xs.size) (i : USize)
    (acc : Float) : Float :=
  if h : i < n then
    have hi := USize.lt_iff_toNat_lt.mp h
    sumFA xs n hn (i + 1) (acc + xs.uget i (by omega))
  else acc

partial def axpyBuf (a : Float) (x : Buffer Float) (n : USize) (hx : n.toNat ≤ x.size)
    (y : Buffer Float) (hy : n.toNat ≤ y.size) (i : USize) : Buffer Float :=
  if h : i < n then
    have hi := USize.lt_iff_toNat_lt.mp h
    let v := a * Buffer.uget x i (by omega) + Buffer.uget y i (by omega)
    axpyBuf a x n hx (Buffer.uset y i v (by omega)) (by simpa using hy) (i + 1)
  else y

partial def axpyFA (a : Float) (x : FloatArray) (n : USize) (hx : n.toNat ≤ x.size)
    (y : FloatArray) (hy : n.toNat ≤ y.size) (i : USize) : FloatArray :=
  if h : i < n then
    have hi := USize.lt_iff_toNat_lt.mp h
    let v := a * x.uget i (by omega) + y.uget i (by omega)
    axpyFA a x n hx (y.uset i v (by omega)) (by rw [size_uset_floatArray]; exact hy) (i + 1)
  else y

partial def axpyBufC (a : Float) (x : Buffer Complex64) (n : USize) (hx : n.toNat ≤ x.size)
    (y : Buffer Complex64) (hy : n.toNat ≤ y.size) (i : USize) : Buffer Complex64 :=
  if h : i < n then
    have hi := USize.lt_iff_toNat_lt.mp h
    let u := Buffer.uget x i (by omega)
    let w := Buffer.uget y i (by omega)
    axpyBufC a x n hx (Buffer.uset y i ⟨a * u.re + w.re, a * u.im + w.im⟩ (by omega))
      (by simpa using hy) (i + 1)
  else y

/-- The same on interleaved floats: `re` at `x[j]`, `im` at `x[j+1]`, `j = 0, 2, 4, …` below `m`
(the number of floats). -/
partial def axpyFAC (a : Float) (x : FloatArray) (m : USize) (hx : m.toNat ≤ x.size)
    (y : FloatArray) (hy : m.toNat ≤ y.size) (j : USize) : FloatArray :=
  if h : j + 1 < m then
    have h1 := USize.lt_iff_toNat_lt.mp h
    if h0 : j < m then
      have h0 := USize.lt_iff_toNat_lt.mp h0
      let re := a * x.uget j (by omega) + y.uget j (by omega)
      let im := a * x.uget (j + 1) (by omega) + y.uget (j + 1) (by omega)
      let y' := y.uset j re (by omega)
      have hy' : m.toNat ≤ y'.size := by rw [size_uset_floatArray]; exact hy
      axpyFAC a x m hx (y'.uset (j + 1) im (by omega)) (by rw [size_uset_floatArray]; exact hy')
        (j + 2)
    else y
  else y

partial def sumBufC (xs : Buffer Complex64) (n : USize) (hn : n.toNat ≤ xs.size) (i : USize)
    (acc : Float) : Float :=
  if h : i < n then
    have hi := USize.lt_iff_toNat_lt.mp h
    let z := Buffer.uget xs i (by omega)
    sumBufC xs n hn (i + 1) (acc + z.re + z.im)
  else acc

/-! ### Data -/

def value (i salt : Nat) : Float := Float.ofNat ((i * 17 + salt * 31 + 13) % 1024) / 1024.0

def makeBuf (n salt : Nat) : Buffer Float := Id.run do
  let mut xs : Buffer Float := Buffer.emptyWithCapacity n
  for i in [0:n] do
    xs := xs.push (value i salt)
  return xs

def makeFA (n salt : Nat) : FloatArray := Id.run do
  let mut xs := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    xs := xs.push (value i salt)
  return xs

def makeBufC (n salt : Nat) : Buffer Complex64 := Id.run do
  let mut xs : Buffer Complex64 := Buffer.emptyWithCapacity n
  for i in [0:n] do
    xs := xs.push ⟨value (2 * i) salt, value (2 * i + 1) salt⟩
  return xs

/-! ### Harness -/

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

def printRow (name total perRun checksum : String) : IO Unit :=
  IO.println s!"{padRight 34 name}{padRight 12 total}{padRight 18 perRun}{checksum}"

def report (name : String) (runs : Nat) (elapsedNs : Nat) (check : Float) : IO Unit := do
  let perRun := Float.ofNat elapsedNs / Float.ofNat runs / 1000000.0
  printRow name s!"{elapsedNs / 1000000}ms" s!"{perRun}ms/run" s!"{check}"

theorem toUSize_toNat_le (m : Nat) : m.toUSize.toNat ≤ m := by
  simp only [Nat.toUSize]
  exact Nat.mod_le _ _

/-- Time `runs` calls of `loop`; the argument differs on every call. -/
def sumBench (name : String) (n runs : Nat) (loop : Float → Float) : IO Unit := do
  let mut guard := loop 0.0
  let start ← IO.monoNanosNow
  for run in [0:runs] do
    guard := guard * 0.0 + loop (Float.ofNat run)
  let stop ← IO.monoNanosNow
  report s!"{name} n={n}" runs (stop - start) guard

def runSize (n runs : Nat) : IO Unit := do
  let a : Float := 0.5
  let xb := makeBuf n 1
  let yb := makeBuf n 2
  let xf := makeFA n 1
  let yf := makeFA n 2
  let m := min (min xb.size yb.size) (min xf.size yf.size)
  let mu := m.toUSize
  have hmu : mu.toNat ≤ m := toUSize_toNat_le m
  have hxb : mu.toNat ≤ xb.size := Nat.le_trans hmu (by simp only [m]; omega)
  have hyb : mu.toNat ≤ yb.size := Nat.le_trans hmu (by simp only [m]; omega)
  have hxf : mu.toNat ≤ xf.size := Nat.le_trans hmu (by simp only [m]; omega)
  have hyf : mu.toNat ≤ yf.size := Nat.le_trans hmu (by simp only [m]; omega)
  -- warm up and keep the data alive
  IO.println s!"data: n={n} runs={runs} sizes {xb.size} {yb.size} {xf.size} {yf.size}"
  sumBench "sum    Buffer   " n runs fun acc => sumBuf xb mu hxb 0 acc
  sumBench "sum    FloatArray" n runs fun acc => sumFA xf mu hxf 0 acc
  -- axpy: `y` is threaded through the repetitions, so it stays exclusive
  let mut y := axpyBuf a xb mu hxb yb hyb 0
  let start ← IO.monoNanosNow
  for _ in [0:runs] do
    y := if h : mu.toNat ≤ y.size then axpyBuf a xb mu hxb y h 0 else y
  let stop ← IO.monoNanosNow
  report s!"axpy   Buffer    n={n}" runs (stop - start) (if h : mu.toNat ≤ y.size then sumBuf y mu h 0 0.0 else 0.0)
  let mut z := axpyFA a xf mu hxf yf hyf 0
  let start ← IO.monoNanosNow
  for _ in [0:runs] do
    z := if h : mu.toNat ≤ z.size then axpyFA a xf mu hxf z h 0 else z
  let stop ← IO.monoNanosNow
  report s!"axpy   FloatArray n={n}" runs (stop - start) (if h : mu.toNat ≤ z.size then sumFA z mu h 0 0.0 else 0.0)

def runComplex (n runs : Nat) : IO Unit := do
  let a : Float := 0.5
  let xb := makeBufC n 1
  let yb := makeBufC n 2
  let xf := makeFA (2 * n) 1
  let yf := makeFA (2 * n) 2
  let m := min (min xb.size yb.size) (min (xf.size / 2) (yf.size / 2))
  let mu := m.toUSize
  have hmu : mu.toNat ≤ m := toUSize_toNat_le m
  have hxb : mu.toNat ≤ xb.size := Nat.le_trans hmu (by simp only [m]; omega)
  have hyb : mu.toNat ≤ yb.size := Nat.le_trans hmu (by simp only [m]; omega)
  let m2 := 2 * m
  let mu2 := m2.toUSize
  have hmu2 : mu2.toNat ≤ m2 := toUSize_toNat_le m2
  have hxf : mu2.toNat ≤ xf.size := Nat.le_trans hmu2 (by simp only [m2, m]; omega)
  have hyf : mu2.toNat ≤ yf.size := Nat.le_trans hmu2 (by simp only [m2, m]; omega)
  let mut y := axpyBufC a xb mu hxb yb hyb 0
  let start ← IO.monoNanosNow
  for _ in [0:runs] do
    y := if h : mu.toNat ≤ y.size then axpyBufC a xb mu hxb y h 0 else y
  let stop ← IO.monoNanosNow
  report s!"axpyC  Buffer    n={n}" runs (stop - start) (if h : mu.toNat ≤ y.size then sumBufC y mu h 0 0.0 else 0.0)
  let mut z := axpyFAC a xf mu2 hxf yf hyf 0
  let start ← IO.monoNanosNow
  for _ in [0:runs] do
    z := if h : mu2.toNat ≤ z.size then axpyFAC a xf mu2 hxf z h 0 else z
  let stop ← IO.monoNanosNow
  let zs := z.size.toUSize
  report s!"axpyC  FloatArray n={n}" runs (stop - start)
    (if h : zs.toNat ≤ z.size then sumFA z zs h 0 0.0 else 0.0)

/-! ### Allocation and in-place construction -/

/-- `m` copies of `x` on zeroed memory: the zero fill followed by one write per element (what
`replicate` did before uninitialised allocation). -/
def replicateZeroed (m : Nat) (x : Float) : Buffer Float :=
  Buffer.replicateInPlace (Buffer.ofByteArray (Bytes.zeros (m * 8)) : Buffer (Uninitialized 8)) x

def axpyZip (a : Float) (x y : Buffer Float) : Buffer Float :=
  if h : x.size = y.size then Buffer.zipWithInPlace (fun yi xi => a * xi + yi) y x h else y

def bufSum (xs : Buffer Float) : Float :=
  let mu := xs.size.toUSize
  if h : mu.toNat ≤ xs.size then sumBuf xs mu h 0 0.0 else 0.0

/-- Time `runs` constructions; each result is consumed (its sum) so that none is optimised away. -/
def buildBench (name : String) (n runs : Nat) (build : Nat → Buffer Float) : IO Unit := do
  let mut acc := 0.0
  let start ← IO.monoNanosNow
  for run in [0:runs] do
    let b := build run
    acc := acc + (if h : 0 < b.size then b.get 0 h else 0.0)
  let stop ← IO.monoNanosNow
  report s!"{name} n={n}" runs (stop - start) acc

/-- `a` is a run-time argument and `r` is converted with `UInt64.toFloat` on purpose: in Lean
v4.36.0 `Float.ofScientific` (float literals) and `Float.ofNat`/`Nat.toFloat` are implemented in
Lean through `Float.Model`, about 100 ns per call, and a literal that specialisation substitutes
into a loop is recomputed at every element. -/
def runInit (n runs : Nat) (a : Float) : IO Unit := do
  buildBench "replicate (uninit)  " n runs fun r => Buffer.replicate n r.toFloat
  buildBench "replicate (zeroed)  " n runs fun r => replicateZeroed n r.toFloat
  let src := makeBuf n 3
  buildBench "ofFn  (copy of src) " n runs fun _ => Buffer.ofFn n fun i =>
    if h : i.val < src.size then src.get i h else 0
  buildBench "ofUFn (copy of src) " n runs fun _ => Buffer.ofUFn n fun i _ =>
    if h : i.toNat < src.size then src.uget i h else 0
  buildBench "push  (copy of src) " n runs fun _ => Id.run do
    let mut b : Buffer Float := Buffer.emptyWithCapacity n
    for i in [0:n] do
      b := b.push (if h : i < src.size then src.get i h else 0)
    return b
  -- element-wise axpy into a fresh buffer: `zipWith`, against `uget`/`uset` into a copy
  let xb := makeBuf n 1
  let yb := makeBuf n 2
  buildBench "zipWith (allocating)" n runs fun r =>
    Buffer.zipWith (fun yi xi => a * xi + yi + r.toUInt64.toFloat) yb xb
  -- in place: `zipWithInPlace` against the hand-written `uget`/`uset` loop
  let mut y := makeBuf n 4
  let start ← IO.monoNanosNow
  for _ in [0:runs] do
    y := axpyZip a xb y
  let stop ← IO.monoNanosNow
  report s!"axpy   zipWithInPlace n={n}" runs (stop - start) (bufSum y)
  let mu := xb.size.toUSize
  have hxb : mu.toNat ≤ xb.size := toUSize_toNat_le _
  let mut z := makeBuf n 5
  let start ← IO.monoNanosNow
  for _ in [0:runs] do
    z := if h : mu.toNat ≤ z.size then axpyBuf a xb mu hxb z h 0 else z
  let stop ← IO.monoNanosNow
  report s!"axpy   uget/uset      n={n}" runs (stop - start) (bufSum z)

end Benchmarks.BufferBenchmark

open Benchmarks.BufferBenchmark in
def main : IO Unit := do
  IO.println s!"{padRight 34 "name"}{padRight 12 "total"}{padRight 18 "per-run"}checksum"
  runSize 4096 20000
  runSize 10000000 10
  runComplex 2048 20000
  runComplex 5000000 10
  let a ← pure (0.5 : Float)
  runInit 4096 20000 a
  runInit 10000000 10 a
