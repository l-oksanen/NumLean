import NumLean

/-!
# Tensor operations on `Float^[n]`, `Float32^[n]`, `Complex64^[n]`

Rule 9 of the storage plan compares every replaced storage path with its replacement, so this file
uses only the public tensor API that survives the storage switch: `Float^[n]`, `Tensor.ofFn`,
`x[i]`, `x[i] := v`, `x + y`, `a • x`, `Axpy.axpy a x y`, `inner Float x y`, `Tensor.matVecMul`
and `Tensor.matMul`. The identical file is run before and after the switch.

Phase 5 adds the rows for nested tensors (`x[i] := row` with `x : Tensor (Float^[k]) (Fin n)`) and
for views (`InjectiveView` `+`, `View.dot`, `*ᵥ` of views); they use `Tensor.ofFn`, `Tensor.toView`,
`Tensor.mkView`, `View.toInjective`, the layout constructors, notation and instance search only.

Every row is a loop of `reps` repetitions, timed `trials` times; the output of a repetition is the
input of the next, so updates are in place. Inputs are built outside the timed region. Scalar
constants come from `runtimeOne` (a value the compiler cannot see): in Lean v4.35.0 a literal that
is substituted into a loop costs ~100 ns per element without `FastLiterals`. The matrices are Householder
reflections `I - 2 v vᵀ` (`v = ±1/√n`), which keep the threaded vector/matrix at constant norm.

Run with `lake exe tensorOpsBenchmark`; the table has the median and the minimum over the trials
(µs per repetition) and a checksum of the result.
-/

open NumLean

namespace Benchmarks.TensorOpsBenchmark

/-- `Tensor.ofFn` needs a default element. -/
local instance : Inhabited Complex64 := ⟨⟨0, 0⟩⟩
local instance : Inhabited Complex32 := ⟨⟨0, 0⟩⟩

/-! ### Harness -/

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

def printRow (name n reps median best checksum : String) : IO Unit :=
  IO.println s!"{padRight 30 name}{padRight 10 n}{padRight 8 reps}{padRight 14 median}{padRight 14 best}{checksum}"

/-- A float equal to `1` that the compiler cannot see. -/
def runtimeOne : IO Float := do
  let t ← IO.monoNanosNow
  return t.toUInt64.toFloat * 0.0 + 1.0

def trials : Nat := 7

/-- Median and minimum, over `trials` trials of `reps` repetitions each, of the time of
`step` iterated on its own output (µs per repetition). One untimed repetition first, so that the
state is exclusive. -/
@[inline] def measure {α : Type} (name : String) (n reps : Nat) (init : α) (step : α → α)
    (check : α → Float) : IO Unit := do
  let mut s := step init
  let mut times : Array Float := #[]
  for _ in [0:trials] do
    let t0 ← IO.monoNanosNow
    for _ in [0:reps] do
      s := step s
    let t1 ← IO.monoNanosNow
    times := times.push ((t1 - t0).toUInt64.toFloat / 1000.0 / reps.toUInt64.toFloat)
  let sorted := times.qsort (· < ·)
  printRow name s!"{n}" s!"{reps}" s!"{sorted[trials / 2]!}" s!"{sorted[0]!}" s!"{check s}"

/-! ### Data -/

/-- Cheap element values in `[-1, 1)`, `s` is a run-time scale. -/
def value (i : Nat) (s : Float) : Float :=
  (((i * 17 + 13) % 1024).toUInt64.toFloat / 512.0 - 1.0) * s

def mkFloat (n : Nat) (s : Float) : Float^[n] :=
  Tensor.ofFn fun i : Fin n => value i.val s

def mkFloat32 (n : Nat) (s : Float) : Float32^[n] :=
  Tensor.ofFn fun i : Fin n => (value i.val s).toFloat32

def mkComplex (n : Nat) (s : Float) : Complex64^[n] :=
  Tensor.ofFn fun i : Fin n => ⟨value i.val s, value (i.val + 7) s⟩

def mkComplex32 (n : Nat) (s : Float) : Complex32^[n] :=
  Tensor.ofFn fun i : Fin n => ⟨(value i.val s).toFloat32, (value (i.val + 7) s).toFloat32⟩

/-- Entry `(i, j)` of `I - 2 v vᵀ` with `v_i = ±1/√n` (`n` a power of two so that everything is
exact). -/
def hhEntry (n i j : Nat) : Float :=
  let c := 2.0 / n.toUInt64.toFloat
  let sgn : Float := if (i + j) % 2 == 0 then 1.0 else -1.0
  (if i == j then 1.0 else 0.0) - c * sgn

def householder (n : Nat) : Float^[n, n] :=
  Tensor.ofFn fun (ij : Fin n × Fin n) => hhEntry n ij.1.val ij.2.val

/-! ### Loops -/

def sumFloat (x : Float^[n]) : Float := Id.run do
  let mut s := 0.0
  for h : i in [0:n] do
    s := s + x[(⟨i, h.upper⟩ : Fin n)]
  return s

def sumFloat32 (x : Float32^[n]) : Float := Id.run do
  let mut s : Float32 := 0.0
  for h : i in [0:n] do
    s := s + x[(⟨i, h.upper⟩ : Fin n)]
  return s.toFloat

def sumComplex (x : Complex64^[n]) : Float := Id.run do
  let mut s := 0.0
  for h : i in [0:n] do
    let z := x[(⟨i, h.upper⟩ : Fin n)]
    s := s + z.re + z.im
  return s

def sumComplex32 (x : Complex32^[n]) : Float := Id.run do
  let mut s : Float32 := 0.0
  for h : i in [0:n] do
    let z := x[(⟨i, h.upper⟩ : Fin n)]
    s := s + z.re + z.im
  return s.toFloat

def sumMatrix (x : Float^[n, n]) : Float := Id.run do
  let mut s := 0.0
  for hi : i in [0:n] do
    for hj : j in [0:n] do
      s := s + x[((⟨i, hi.upper⟩ : Fin n), (⟨j, hj.upper⟩ : Fin n))]
  return s

/-- Writes `v + i` into every element (`v` changes from repetition to repetition). -/
def setFloat (x : Float^[n]) (v : Float) : Float^[n] := Id.run do
  let mut x := x
  for h : i in [0:n] do
    x[(⟨i, h.upper⟩ : Fin n)] := v + i.toUInt64.toFloat
  return x

def setFloat32 (x : Float32^[n]) (v : Float32) : Float32^[n] := Id.run do
  let mut x := x
  for h : i in [0:n] do
    x[(⟨i, h.upper⟩ : Fin n)] := v + i.toUInt64.toFloat32
  return x

def setComplex (x : Complex64^[n]) (v : Float) : Complex64^[n] := Id.run do
  let mut x := x
  for h : i in [0:n] do
    x[(⟨i, h.upper⟩ : Fin n)] := ⟨v + i.toUInt64.toFloat, v - i.toUInt64.toFloat⟩
  return x

/-- Row `i` of the result is `mkFloat k (s + i)`. -/
def mkRows (n k : Nat) (s : Float) : Tensor (Float^[k]) (Fin n) :=
  Tensor.ofFn fun i : Fin n => mkFloat k (s + i.val.toUInt64.toFloat)

/-- Sum of all entries of all rows. -/
def sumRows (x : Tensor (Float^[k]) (Fin n)) : Float := Id.run do
  let mut s := 0.0
  for h : i in [0:n] do
    s := s + sumFloat x[(⟨i, h.upper⟩ : Fin n)]
  return s

/-- Writes `row` into every row of `x`. -/
def setRows (x : Tensor (Float^[k]) (Fin n)) (row : Float^[k]) : Tensor (Float^[k]) (Fin n) :=
  Id.run do
    let mut x := x
    for h : i in [0:n] do
      x[(⟨i, h.upper⟩ : Fin n)] := row
    return x

/-! ### Views -/

/-- The rows and columns `0, 2, …, 2 (n - 1)` of a `2n × 2n` matrix. -/
def stridedLayout (n : Nat) : Tensor.Layout h(n, n) h(2 * n, 2 * n) :=
  (FinHTupleMap.strided1D 0 2 (by omega) : FinHTupleMap h(n) h(2 * n)).pair
    (FinHTupleMap.strided1D 0 2 (by omega) : FinHTupleMap h(n) h(2 * n))

theorem injective_stridedLayout (n : Nat) : (stridedLayout n).Injective :=
  FinHTupleMap.injective_of_pair
    (FinHTupleMap.injective_strided1D 0 2 (by omega))
    (FinHTupleMap.injective_strided1D 0 2 (by omega))

/-- The transpose: `(j, i) ↦ (i, j)`. -/
def transposeLayout (n : Nat) : Tensor.Layout h(n, n) h(n, n) :=
  (FinHTupleMap.sndMap h(n) h(n)).prod (FinHTupleMap.fstMap h(n) h(n))

/-- A `2n × 2n` matrix whose even rows and columns are `householder n` and whose other entries are
cheap values: `stridedLayout n` selects the reflection, so threaded vectors keep their norm. -/
def stridedBase (n : Nat) (s : Float) : Float^[2 * n, 2 * n] :=
  Tensor.ofFn fun (ij : Fin (2 * n) × Fin (2 * n)) =>
    if ij.1.val % 2 == 0 && ij.2.val % 2 == 0 then hhEntry n (ij.1.val / 2) (ij.2.val / 2)
    else value (ij.1.val * 2 * n + ij.2.val) s

/-- The reflection as a strided view of `stridedBase n s`. -/
def stridedHouseholder (n : Nat) (s : Float) :
    Tensor.View Float (Fin n × Fin n) (Fin (2 * n) × Fin (2 * n)) :=
  (stridedBase n s).mkView (stridedLayout n)

/-- The (symmetric) reflection through the transposed layout. -/
def transposedHouseholder (n : Nat) : Tensor.View Float (Fin n × Fin n) (Fin n × Fin n) :=
  (householder n).mkView (transposeLayout n)

/-! ### Benchmarks -/

/-- The element in the middle: consumes a freshly built tensor without a pass over it. -/
def middle (x : Float^[n]) : Float :=
  if h : n / 2 < n then x[(⟨n / 2, h⟩ : Fin n)] else 0.0

/-- `one` is `1` at run time; the scale factors are close to `1` so that threaded results stay
finite and normal. -/
def benchFloat (n reps : Nat) (one : Float) : IO Unit := do
  let a := one - 1e-7 * one
  let eps := 1e-9 * one
  let x := mkFloat n one
  let y := mkFloat n (2.0 * one)
  measure "Float  Tensor.ofFn" n reps 0.0 (fun t => t * 0.0 + middle (mkFloat n (one + t * 0.0))) id
  measure "Float  sum x[i]" n reps 0.0 (fun t => t * 0.0 + sumFloat x + one) id
  measure "Float  set x[i] := v" n reps (x, 0.0) (fun (z, k) => (setFloat z (k + one), k + one))
    (fun (z, _) => sumFloat z)
  measure "Float  x + y" n reps x (fun z => z + y) sumFloat
  measure "Float  a • x" n reps x (fun z => a • z) sumFloat
  measure "Float  Axpy.axpy a x y" n reps y (fun z => Axpy.axpy eps x z) sumFloat
  measure "Float  inner Float x y" n reps 0.0 (fun t => t * 0.0 + inner Float x y + one) id

def benchFloat32 (n reps : Nat) (one : Float) : IO Unit := do
  let x := mkFloat32 n one
  measure "Float32 sum x[i]" n reps 0.0 (fun t => t * 0.0 + sumFloat32 x + one) id
  measure "Float32 set x[i] := v" n reps (x, (0.0 : Float32))
    (fun (z, k) => (setFloat32 z (k + one.toFloat32), k + one.toFloat32))
    (fun (z, _) => sumFloat32 z)

def benchComplex (n reps : Nat) (one : Float) : IO Unit := do
  let c : Complex64 := ⟨one - 1e-7 * one, 1e-7 * one⟩
  let x := mkComplex n one
  let y := mkComplex n (2.0 * one)
  measure "Complex64 sum x[i]" n reps 0.0 (fun t => t * 0.0 + sumComplex x + one) id
  measure "Complex64 set x[i] := v" n reps (x, 0.0) (fun (z, k) => (setComplex z (k + one), k + one))
    (fun (z, _) => sumComplex z)
  measure "Complex64 x + y" n reps x (fun z => z + y) sumComplex
  measure "Complex64 c • x" n reps x (fun z => c • z) sumComplex
  let r := one - 1e-7 * one
  let eps := 1e-9 * one
  measure "Complex64 r • x" n reps x (fun z => r • z) sumComplex
  measure "Complex64 Axpy.axpy r x y" n reps y (fun z => Axpy.axpy eps x z) sumComplex
  measure "Complex64 inner Float x y" n reps 0.0 (fun t => t * 0.0 + inner Float x y + one) id

def benchComplex32 (n reps : Nat) (one : Float) : IO Unit := do
  let r : Float32 := (one - 1e-7 * one).toFloat32
  let eps : Float32 := (1e-9 * one).toFloat32
  let x := mkComplex32 n one
  let y := mkComplex32 n (2.0 * one)
  measure "Complex32 r • x" n reps x (fun z => r • z) sumComplex32
  measure "Complex32 Axpy.axpy r x y" n reps y (fun z => Axpy.axpy eps x z) sumComplex32
  measure "Complex32 inner Float32 x y" n reps 0.0
    (fun t => t * 0.0 + (inner Float32 x y).toFloat + one) id

def benchLinearAlgebra (nv reps nm repsMat : Nat) (one : Float) : IO Unit := do
  let A := householder nv
  let x := mkFloat nv one
  measure "Float  matVecMul" nv reps x (fun z => Tensor.matVecMul A z) sumFloat
  let B := householder nm
  let Z : Float^[nm, nm] := Tensor.ofFn fun (ij : Fin nm × Fin nm) => value (ij.1.val * nm + ij.2.val) one
  measure "Float  matMul" nm repsMat Z (fun Z => Tensor.matMul B Z) sumMatrix

/-- `x[i] := row` for every row of `x : Tensor (Float^[k]) (Fin n)`; the written row alternates
between two values. -/
def benchRows (n k reps : Nat) (one : Float) : IO Unit := do
  let x := mkRows n k one
  let r₁ := mkFloat k one
  let r₂ := mkFloat k (2.0 * one)
  measure s!"Float^[{k}] set x[i] := row" n reps (x, true)
    (fun (z, b) => (setRows z (if b then r₁ else r₂), !b)) (fun (z, _) => sumRows z)

/-- Views of `n × n` matrices (`2n × 2n` underneath for the strided ones) and `+`, `dot`, `*ᵥ`. -/
def benchViews (n reps nm repsMat : Nat) (one : Float) : IO Unit := do
  let big := stridedBase n one
  let y := (stridedBase n (2.0 * one * 1e-9)).mkView (stridedLayout n)
  -- `InjectiveView + View`
  let dst : Tensor Float (Fin n × Fin n) := Tensor.ofFn fun ij => value (ij.1.val * n + ij.2.val) one
  measure "Float  inj.view + strided" n reps dst.toView.toInjectiveView (fun z => z + y)
    (fun z => sumMatrix z.data)
  measure "Float  strided + strided" n reps (big.mkView (stridedLayout n) |>.toInjective (injective_stridedLayout n))
    (fun z => z + y) (fun z => sumMatrix z.data)
  -- `View.dot`
  let x := stridedHouseholder n one
  let xT := transposedHouseholder n
  measure "Float  View.dot strided" n reps 0.0 (fun t => t * 0.0 + x.dot y + one) id
  measure "Float  View.dot transp." n reps 0.0 (fun t => t * 0.0 + xT.dot ((householder n).toView.toView) + one) id
  -- `*ᵥ`
  let v := mkFloat n one
  measure "Float  View mat*ᵥvec strided" n reps v (fun z => (stridedHouseholder n one *ᵥ z.toView.toView : Float^[n]))
    sumFloat
  measure "Float  View mat*ᵥvec transp." n reps v (fun z => (transposedHouseholder n *ᵥ z.toView.toView : Float^[n]))
    sumFloat
  let Z : Float^[nm, nm] := Tensor.ofFn fun (ij : Fin nm × Fin nm) => value (ij.1.val * nm + ij.2.val) one
  measure "Float  View mat*ᵥmat strided" nm repsMat Z
    (fun Z => (stridedHouseholder nm one *ᵥ Z.toView.toView : Float^[nm, nm])) sumMatrix
  measure "Float  View mat*ᵥmat transp." nm repsMat Z
    (fun Z => (transposedHouseholder nm *ᵥ Z.toView.toView : Float^[nm, nm])) sumMatrix

end Benchmarks.TensorOpsBenchmark

open Benchmarks.TensorOpsBenchmark in
def main : IO Unit := do
  let one ← runtimeOne
  IO.println s!"{padRight 30 "name"}{padRight 10 "n"}{padRight 8 "reps"}{padRight 14 "median us"}{padRight 14 "min us"}checksum"
  for (n, reps) in [(4096, 20000), (1000000, 20)] do
    benchFloat n reps one
    benchFloat32 n reps one
    benchComplex n reps one
    benchComplex32 n reps one
  benchLinearAlgebra 256 400 128 5 one
  benchRows 4096 4 2000 one
  benchRows 1024 64 2000 one
  benchViews 128 400 128 5 one
