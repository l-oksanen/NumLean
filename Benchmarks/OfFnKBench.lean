import NumLean
import NumLean.Kernel.Compile
import NumLean.Kernel.OfFnLemmas

/-!
# `Tensor.ofFnK` against `Tensor.ofFn`

`lake build ofFnKBench && taskset -c <core> .lake/build/bin/ofFnKBench`

Each case is one body written twice, `Tensor.ofFn fun j => …` and `Tensor.ofFnK fun j => …`, at `Float64`. The
second is translated to a kernel by `compile_ofFn` and runs as compiled C (`@[kernel_extern]`). For every case and
size: whether the two tensors agree bit for bit, and the median time of each in ns per element.

The cases are bodies of the GradBench benchmarks of NumLeanAD:

* `scale2`: `2 · A[i, j]` over `Fin m × Fin n` (the case D of `FinIndexBench`: the decode of a pair index);
* `minor`: the minor of `det` (a pair index, `succ`/`castSucc`, an `if` on the index);
* `ode`: the right side of `ode` (a `dite`, a read at `i - 1`);
* `cell`: the cell of `lstm` (`let`s, `exp`, reads with four indices);
* `transpose`: `A[j, i]`.
-/

open NumLean NumLean.Tensor NumLean.KernelLang

/-! ### The cases -/

@[inline] def sigmoid (x : Float64) : Float64 := 1 / (1 + ROps.exp (-x))

@[noinline] def scale2F (A : Float64^[m, n]) : Float64^[m, n] := Tensor.ofFn fun ij => A[ij.1, ij.2] * 2
@[noinline] def scale2K (A : Float64^[m, n]) : Float64^[m, n] := Tensor.ofFnK fun ij => A[ij.1, ij.2] * 2

@[noinline] def minorF (A : Float64^[m + 2, m + 2]) (j : Fin (m + 2)) : Float64^[m + 1, m + 1] :=
  Tensor.ofFn fun rc => A[rc.1.succ, if rc.2.val < j.val then rc.2.castSucc else rc.2.succ]
@[noinline] def minorK (A : Float64^[m + 2, m + 2]) (j : Fin (m + 2)) : Float64^[m + 1, m + 1] :=
  Tensor.ofFnK fun rc => A[rc.1.succ, if rc.2.val < j.val then rc.2.castSucc else rc.2.succ]

@[noinline] def odeF (x y : Float64^[n]) : Float64^[n] :=
  Tensor.ofFn fun i => if h : i.val = 0 then x[i] else x[i] * y[(⟨i.val - 1, by omega⟩ : Fin n)]
@[noinline] def odeK (x y : Float64^[n]) : Float64^[n] :=
  Tensor.ofFnK fun i => if h : i.val = 0 then x[i] else x[i] * y[(⟨i.val - 1, by omega⟩ : Fin n)]

@[noinline] def cellF (input hidden cell : Float64^[b]) (W : Float64^[l, 2, 4, b]) (i : Fin l) : Float64^[b] :=
  Tensor.ofFn fun j =>
    let f := sigmoid (input[j] * W[i, 0, 0, j] + W[i, 1, 0, j])
    let g := sigmoid (hidden[j] * W[i, 0, 1, j] + W[i, 1, 1, j])
    cell[j] * f + g * hidden[j]
@[noinline] def cellK (input hidden cell : Float64^[b]) (W : Float64^[l, 2, 4, b]) (i : Fin l) : Float64^[b] :=
  Tensor.ofFnK fun j =>
    let f := sigmoid (input[j] * W[i, 0, 0, j] + W[i, 1, 0, j])
    let g := sigmoid (hidden[j] * W[i, 0, 1, j] + W[i, 1, 1, j])
    cell[j] * f + g * hidden[j]

@[noinline] def transposeF (A : Float64^[m, n]) : Float64^[n, m] := Tensor.ofFn fun ij => A[ij.2, ij.1]
@[noinline] def transposeK (A : Float64^[m, n]) : Float64^[n, m] := Tensor.ofFnK fun ij => A[ij.2, ij.1]

/-! ### Harness -/

@[noinline] def call {α : Type} (p : Unit → α) : IO α := pure (p ())

def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  if s.isEmpty then 0 else s[s.size / 2]!

/-- One warm-up and `reps` timed runs: the median in ns and the result. -/
def timeIt {α : Type} (reps : Nat) (p : Unit → α) : IO (Nat × α) := do
  let mut r ← call p
  let mut times : Array Nat := #[]
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    r ← call p
    let t1 ← IO.monoNanosNow
    times := times.push (t1 - t0)
  return (median times, r)

/-- The two tensors agree bit for bit. -/
def sameBits {I : Type} {nI : Nat} [IndexType I nI] (x y : Float64^[I]) : Bool :=
  (List.finRange nI).all fun k =>
    (x[IndexType.fromFin (I := I) k]).toBits == (y[IndexType.fromFin (I := I) k]).toBits

def fixed2 (x : Float) : String :=
  let c := (x * 100 + 0.5).floor.toUInt64.toNat
  s!"{c / 100}.{(c % 100) / 10}{c % 10}"

/-- A value that varies with the position, with both signs. -/
def val (k : Nat) : Float64 := (((k * 7919) % 1000).toFloat - 500) / 37

def vec (n : Nat) (s : Nat) : Float64^[n] := Tensor.ofFn fun i => val (i.val + s)
def mat (m n : Nat) (s : Nat) : Float64^[m, n] := Tensor.ofFn fun ij => val (ij.1.val * n + ij.2.val + s)

/-- One line of the table. -/
def row {I : Type} {nI : Nat} [IndexType I nI] (name : String) (size : String) (reps : Nat)
    (f k : Unit → Float64^[I]) : IO Bool := do
  let (tf, xf) ← timeIt reps f
  let (tk, xk) ← timeIt reps k
  let ok := sameBits xf xk
  let n := max nI 1
  IO.println s!"| {name} | {size} | {fixed2 (tf.toFloat / n.toFloat)} | {fixed2 (tk.toFloat / n.toFloat)} | \
    {fixed2 (tf.toFloat / (max tk 1).toFloat)}× | {if ok then "yes" else "NO"} |"
  return ok

def main (args : List String) : IO UInt32 := do
  let reps := match args with
    | ["--reps", r] => r.toNat!
    | _ => 21
  IO.println "| case | size | `ofFn` ns/elem | `ofFnK` ns/elem | speed-up | same bits |"
  IO.println "|---|---|---:|---:|---:|---|"
  let mut ok := true
  for (m, n) in [(0, 0), (1, 1), (3, 5), (64, 64), (1000, 1000)] do
    let A := mat m n 1
    ok := ok && (← row "scale2" s!"{m}×{n}" reps (fun _ => scale2F A) (fun _ => scale2K A))
    ok := ok && (← row "transpose" s!"{m}×{n}" reps (fun _ => transposeF A) (fun _ => transposeK A))
  for m in [0, 3, 10, 100, 1000] do
    let A := mat (m + 2) (m + 2) 3
    let j : Fin (m + 2) := ⟨(m + 2) / 2, by omega⟩
    ok := ok && (← row "minor" s!"{m + 1}×{m + 1}" reps (fun _ => minorF A j) (fun _ => minorK A j))
  for n in [1, 2, 10, 1000, 1000000] do
    let x := vec n 1
    let y := vec n 2
    ok := ok && (← row "ode" s!"{n}" reps (fun _ => odeF x y) (fun _ => odeK x y))
  for b in [1, 4, 100, 10000, 1000000] do
    let input := vec b 1
    let hidden := vec b 2
    let cell := vec b 3
    let W : Float64^[2, 2, 4, b] := Tensor.ofFn fun ijkl =>
      val (ijkl.1.val * 1000 + ijkl.2.1.val * 100 + ijkl.2.2.1.val * 10 + ijkl.2.2.2.val) / 300
    let i : Fin 2 := 1
    ok := ok && (← row "cell" s!"{b}" reps (fun _ => cellF input hidden cell W i)
      (fun _ => cellK input hidden cell W i))
  IO.println (if ok then "all results agree bit for bit" else "SOME RESULTS DIFFER")
  return if ok then 0 else 1
