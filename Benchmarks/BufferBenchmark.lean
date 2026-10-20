import NumLean.Data.Buffer

/-!
Element loops on `Buffer Float` against `FloatArray`: sum and axpy `y[i] := a * x[i] + y[i]`.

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

end Benchmarks.BufferBenchmark

open Benchmarks.BufferBenchmark in
def main : IO Unit := do
  IO.println s!"{padRight 34 "name"}{padRight 12 "total"}{padRight 18 "per-run"}checksum"
  runSize 4096 20000
  runSize 10000000 10
