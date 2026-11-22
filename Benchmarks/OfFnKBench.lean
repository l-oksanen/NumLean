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
    let u := ROps.tanh (hidden[j] * W[i, 0, 2, j] + W[i, 1, 2, j])
    cell[j] * f + g * u
@[noinline] def cellK (input hidden cell : Float64^[b]) (W : Float64^[l, 2, 4, b]) (i : Fin l) : Float64^[b] :=
  Tensor.ofFnK fun j =>
    let f := sigmoid (input[j] * W[i, 0, 0, j] + W[i, 1, 0, j])
    let g := sigmoid (hidden[j] * W[i, 0, 1, j] + W[i, 1, 1, j])
    let u := ROps.tanh (hidden[j] * W[i, 0, 2, j] + W[i, 1, 2, j])
    cell[j] * f + g * u

@[noinline] def transposeF (A : Float64^[m, n]) : Float64^[n, m] := Tensor.ofFn fun ij => A[ij.2, ij.1]
@[noinline] def transposeK (A : Float64^[m, n]) : Float64^[n, m] := Tensor.ofFnK fun ij => A[ij.2, ij.1]

@[inline] def sum (n : Nat) (f : Fin n → Float64) : Float64 := Fin.foldl n (fun s i => s + f i) 0

@[noinline] def sqDistsF (P : Float64^[n, d]) (C : Float64^[k, d]) : Float64^[n, k] :=
  Tensor.ofFn fun ij => sum d fun l => let r := P[ij.1, l] - C[ij.2, l]; r * r
@[noinline] def sqDistsK (P : Float64^[n, d]) (C : Float64^[k, d]) : Float64^[n, k] :=
  Tensor.ofFnK fun ij => sum d fun l => let r := P[ij.1, l] - C[ij.2, l]; r * r

@[inline] def triSize (d : Nat) : Nat := d * (d - 1) / 2

theorem triIdx_lt {d i j : Nat} (hij : i < j) (hj : j < d) :
    i * (2 * d - i - 1) / 2 + (j - i - 1) < triSize d := by
  unfold triSize
  obtain ⟨a, rfl⟩ : ∃ a, d = i + a + 2 := ⟨d - i - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = i + 1 + b := ⟨j - i - 1, by omega⟩
  have h1 : 2 * (i + a + 2) - i - 1 = i + 2 * a + 3 := by omega
  have h2 : i + 1 + b - i - 1 = b := by omega
  have h3 : i + a + 2 - 1 = i + a + 1 := by omega
  rw [h1, h2, h3]
  have hb : b ≤ a := by omega
  have key : i * (i + 2 * a + 3) + 2 * b + 2 ≤ (i + a + 2) * (i + a + 1) := by nlinarith
  generalize i * (i + 2 * a + 3) = P at *
  generalize (i + a + 2) * (i + a + 1) = Q at *
  omega

@[inline] def triIdx {d : Nat} (i j : Fin d) (h : i.val < j.val) : Fin (triSize d) :=
  ⟨i.val * (2 * d - i.val - 1) / 2 + (j.val - i.val - 1), triIdx_lt h j.isLt⟩

@[noinline] def qTimesXF {d : Nat} (qrow : Float64^[d]) (lrow : Float64^[triSize d]) (xc : Float64^[d]) :
    Float64^[d] :=
  Tensor.ofFn fun j => qrow[j] * xc[j] + sum j.val fun i =>
    lrow[triIdx (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d) j i.isLt] * xc[(⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d)]
@[noinline] def qTimesXK {d : Nat} (qrow : Float64^[d]) (lrow : Float64^[triSize d]) (xc : Float64^[d]) :
    Float64^[d] :=
  Tensor.ofFnK fun j => qrow[j] * xc[j] + sum j.val fun i =>
    lrow[triIdx (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d) j i.isLt] * xc[(⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d)]

@[noinline] def nestedF (A : Float64^[p, m]) (B : Float64^[m, n]) : Float64^[p] :=
  Tensor.ofFn fun i => sum m fun j => let t := A[i, j]; t * sum n fun k => B[j, k] * t
@[noinline] def nestedK (A : Float64^[p, m]) (B : Float64^[m, n]) : Float64^[p] :=
  Tensor.ofFnK fun i => sum m fun j => let t := A[i, j]; t * sum n fun k => B[j, k] * t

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
  for (n, k, d) in [(1, 1, 1), (10, 5, 3), (1000, 50, 10), (10000, 100, 64)] do
    let P := mat n d 4
    let C := mat k d 5
    ok := ok && (← row "kmeans dists" s!"{n}×{k}, d = {d}" reps (fun _ => sqDistsF P C) (fun _ => sqDistsK P C))
  for d in [2, 10, 64, 1000] do
    let q := vec d 6
    let l : Float64^[triSize d] := vec _ 7
    let x := vec d 8
    ok := ok && (← row "gmm qTimesX" s!"d = {d}" reps (fun _ => qTimesXF q l x) (fun _ => qTimesXK q l x))
  for (p, m, n) in [(1, 1, 1), (10, 10, 10), (100, 100, 100)] do
    let A := mat p m 9
    let B := mat m n 10
    ok := ok && (← row "nested folds" s!"{p}, {m}×{n}" reps (fun _ => nestedF A B) (fun _ => nestedK A B))
  IO.println (if ok then "all results agree bit for bit" else "SOME RESULTS DIFFER")
  return if ok then 0 else 1
